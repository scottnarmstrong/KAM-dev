// Independent floating-point test from one uninterrupted initial condition.
// Pair represents two binary64 parts. The simultaneous lanes are collocation
// stages of the same orbit. This is not interval arithmetic.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <ctime>
#include <immintrin.h>
#include <limits>
#include <stdexcept>
#include <string>

namespace {
using Vec=double __attribute__((vector_size(64)));
struct Number { double a,b; };
struct Pair { Vec a,b; };
#include "table.h"
using D=std::array<Number,30>;
using Stages=std::array<Pair,30>;
using Fast=std::array<Vec,30>;
static_assert(sizeof(Vec)==64 && std::numeric_limits<double>::is_iec559);
void require(bool ok,const char* s){if(!ok)throw std::runtime_error(s);}

inline Vec wide(double x){return _mm512_set1_pd(x);}
inline Pair wide(Number x){return {wide(x.a),wide(x.b)};}
inline Vec fma(Vec x,Vec y,Vec z){return _mm512_fmadd_pd(x,y,z);}
inline Pair renorm(Vec a,Vec b){const auto s=a+b;return {s,(a-s)+b};}
inline Number renorm(double a,double b){const auto s=a+b;return {s,(a-s)+b};}
inline Pair operator+(Pair x,Pair y){
    const auto s=x.a+y.a, v=s-x.a;
    return renorm(s,((x.a-(s-v))+(y.a-v))+(x.b+y.b));
}
inline Pair operator-(Pair x,Pair y){return x+Pair{-y.a,-y.b};}
inline Number operator+(Number x,Number y){
    const auto s=x.a+y.a,v=s-x.a;
    return renorm(s,((x.a-(s-v))+(y.a-v))+(x.b+y.b));
}
inline Pair operator*(Pair x,Pair y){
    const auto h=x.a*y.a;
    return renorm(h,fma(x.a,y.a,-h)+fma(x.b,y.a,x.a*y.b));
}
// Multiplication by a signed power of two is exact in the working range.
inline Pair scale(Pair x,double y){return {x.a*y,x.b*y};}
inline Number scale(Number x,double y){return {x.a*y,x.b*y};}
inline Pair lane(Pair x,int k){
    const auto i=_mm512_set1_epi64(k);
    return {_mm512_permutexvar_pd(i,x.a),_mm512_permutexvar_pd(i,x.b)};
}
inline Number total(Pair x){
    Number y{};
    for(int k=0;k<8;k++)y=y+Number{x.a[k],x.b[k]};
    return y;
}
inline Pair inverse_cube(Pair r2){
    const auto u=wide(1.)/_mm512_sqrt_pd(r2.a);
    const auto p=u*u;
    const auto l=fma(u,u,-p);
    // 1 - r²*u² from the rounded reciprocal square root. The correction
    // of u³ is (3/2)*(1 - r²*u²)*u³ to first order.
    const auto e=fma(-r2.a,p,wide(1.))-fma(r2.a,l,r2.b*p);
    const auto h=p*u;
    return renorm(h,fma(p,u,-h)+fma(e,h*1.5,l*u));
}
inline Vec inverse_cube(Vec r2){
    const auto w=wide(1.)/_mm512_sqrt_pd(r2);
    return (w*w)*w;
}

template<class T> inline void forces(const T& q,T& a){
    a={};
    for(int i=1;i<10;i++){
        for(int j=0;j<i;j++){
            const auto x=q[3*i]-q[3*j], y=q[3*i+1]-q[3*j+1], z=q[3*i+2]-q[3*j+2];
            if constexpr(std::is_same_v<T,Fast>){
                const auto f=inverse_cube(fma(x,x,fma(y,y,z*z)));
                const auto ti=f*(-mass[j].a), tj=f*mass[i].a;
                a[3*i]=fma(ti,x,a[3*i]);
                a[3*i+1]=fma(ti,y,a[3*i+1]);
                a[3*i+2]=fma(ti,z,a[3*i+2]);
                a[3*j]=fma(tj,x,a[3*j]);
                a[3*j+1]=fma(tj,y,a[3*j+1]);
                a[3*j+2]=fma(tj,z,a[3*j+2]);
            }else{
                const auto f=inverse_cube(x*x+y*y+z*z);
                const auto ti=f*wide(mass[j]), tj=f*wide(mass[i]);
                a[3*i]=a[3*i]-ti*x;
                a[3*i+1]=a[3*i+1]-ti*y;
                a[3*i+2]=a[3*i+2]-ti*z;
                a[3*j]=a[3*j]+tj*x;
                a[3*j+1]=a[3*j+1]+tj*y;
                a[3*j+2]=a[3*j+2]+tj*z;
            }
        }
    }
}

inline Vec integral(Vec z){
    Vec u{};
    #pragma GCC unroll 8
    for(int j=0;j<8;j++)u=fma(kernel[j].a,wide(z[j]),u);
    return u;
}
inline Pair integral(Pair z){
    Pair u{};
    #pragma GCC unroll 8
    for(int j=0;j<8;j++)u=u+kernel[j]*lane(z,j);
    return u;
}

struct Orbit {
    D q,v;
    Orbit(){
        std::copy_n(initial_q,30,q.begin());
        std::copy_n(initial_v,30,v.begin());
    }
    void step(double h,int rough,int fine){
        const auto h2=h*h;
        Stages linear,stage,a;
        Fast start,temp,b;
        for(int i=0;i<30;i++){
            // q_i = q(0) + c_i*h*v(0) + h²*(A²*a)_i.
            linear[i]=wide(q[i])+nodes*wide(scale(v[i],h));
            temp[i]=start[i]=linear[i].a;
        }
        for(int it=0;it<rough;it++){
            forces(temp,b);
            for(int i=0;i<30;i++)temp[i]=fma(wide(h2),integral(b[i]),start[i]);
        }
        for(int i=0;i<30;i++)stage[i]={temp[i],Vec{}};
        for(int it=0;it<fine;it++){
            forces(stage,a);
            if(it+1<fine)for(int i=0;i<30;i++)
                stage[i]=linear[i]+scale(integral(a[i]),h2);
        }
        for(int i=0;i<30;i++){
            q[i]=q[i]+(scale(v[i],h)+scale(total(weights_q*a[i]),h2));
            v[i]=v[i]+scale(total(weights*a[i]),h);
        }
    }
    void read(double* x)const{
        for(int i=0;i<27;i++){
            x[i]=q[i+3].a-q[i%3].a;
            x[i+27]=(v[i+3].a-v[i%3].a)/32.;
        }
    }
    void out(const char* label)const{
        std::printf("%s",label);
        for(auto& d:{q,v})for(auto p:d)std::printf(" %a %a",p.a,p.b);
        std::printf("\n");
    }
};

double error(const Orbit& a,const Orbit& b){
    double high=0;
    for(int j=0;j<30;j++){
        for(int i=0;i<2;i++){
            const auto x=(i?a.v:a.q)[j], y=(i?b.v:b.q)[j];
            high=std::max(high,std::abs((x.a-y.a)+(x.b-y.b))/(i?32.:1.));
        }
    }
    return high;
}
int test(int count,int freq,int rough,int fine){
    Orbit s,accurate,halves,first;
    const double h=1./freq;
    double local=0,local2=0,steps=0;
    auto t=std::clock();
    for(int k=0;k<count;k++){
        if(k%256==0){
            auto a=s,b=s,c=s;
            a.step(h,rough,fine);
            b.step(h,rough+4,fine+4);
            c.step(h/2,rough+4,fine+4);c.step(h/2,rough+4,fine+4);
            local=std::max(local,error(a,b));
            local2=std::max(local2,error(b,c));
        }
        s.step(h,rough,fine);
        if(k==0)s.out("one");
    }
    const double sec=(std::clock()-t)/double(CLOCKS_PER_SEC);
    if(count<=65536){
        for(int k=0;k<count;k++){
            accurate.step(h,rough+3,fine+3);
            halves.step(h/2,rough,fine);halves.step(h/2,rough,fine);
        }
        steps=error(s,halves);
        std::printf("iterations %.6g two_halves %.6g\n",error(s,accurate),steps);
    }
    s.out("last");
    for(int k=0;k<count;k++)s.step(-h,rough,fine);
    std::printf("local %.6g local_halves %.6g reverse %.6g seconds %.4f us_per_tick %.4f\n",
                local,local2,error(s,first),sec,sec*1e6/count);
    return 0;
}
// Distances, energy ratios, squared eccentricities, projected angular
// momenta, signed radial order and largest scaled component speed.
constexpr int fields=74;
constexpr double refs[]{.387,.723,1.,1.524,5.203,9.553,19.220,30.115,39.485};
using Row=std::array<double,fields>;

Row observe(const double* s){
    Row a{};
    for(int i=0;i<9;i++){
        const auto q=s+3*i,v=q+27;
        double r=q[0]*q[0]+q[1]*q[1]+q[2]*q[2];
        double w=v[0]*v[0]+v[1]*v[1]+v[2]*v[2];
        double g=(mass[0].a+mass[i+1].a)/1024.;
        double Lx=q[1]*v[2]-q[2]*v[1],Ly=q[2]*v[0]-q[0]*v[2],Lz=q[0]*v[1]-q[1]*v[0];
        double alpha=2./std::sqrt(r)-w/g;
        a[i]=r;
        a[45+i]=alpha*refs[i];
        a[54+i]=1.-alpha*(Lx*Lx+Ly*Ly+Lz*Lz)/g;
        a[63+i]=32.*Lz;
        for(int k=0;k<3;k++)a[73]=std::max(a[73],std::abs(v[k]));
    }
    int id=9;
    for(int i=0;i<9;i++)for(int j=i+1;j<9;j++){
        double r=0;
        for(int k=0;k<3;k++){
            double x=s[3*i+k]-s[3*j+k];r+=x*x;
        }
        a[id++]=r;
    }
    a[72]=a[8]-a[7];
    return a;
}

FILE* create(const std::string& path,const char* name){
    auto f=std::fopen((path+"/"+name).c_str(),"wbx");require(f,"create data");return f;
}
void put(FILE* f,const double* x,size_t n){
    require(std::fwrite(x,sizeof(double),n,f)==n,"data write");
}

struct Report{
    Row lo,hi,first,last;
    double prev=0;
    int changes=0,cumulative=0;
    void reset(){
        lo.fill(1.e20);hi.fill(-1.e20);first.fill(0);last.fill(0);
        changes=0;
    }
    void add(FILE* f,const Row& t,int tick){
        require(t[72]!=0,"radial tie");
        if(t[72]*prev<0){
            changes++;cumulative++;
            double row[]{double(tick),prev,t[72]};
            put(f,row,3);
        }
        prev=t[72];
        for(int i=0;i<fields;i++){
            const double a=t[i]; require(std::isfinite(a),"nonfinite diagnostic");
            if(lo[i]>a){lo[i]=a;first[i]=tick;}
            if(hi[i]<a){hi[i]=a;last[i]=tick;}
        }
    }
    void write(FILE* f,int tick){
        double prefix[]{double(tick),double(changes)};
        put(f,prefix,2);
        for(auto p:{lo.data(),hi.data(),first.data(),last.data()})put(f,p,fields);
        reset();
    }
};

int run(const char* root,int years,int freq,int rough,int fine){
    require(years%25==0 && years<=1000000 && freq<=1024,"production dates");
    FILE *annual=create(root,"annual.f64"),*extrema=create(root,"extrema.f64"),
         *turn=create(root,"events.f64"),*high=create(root,"inertial.f64");
    const int count=years*freq;
    const double h=1./freq;
    Orbit x;
    Report info;
    info.reset();
    const auto t=std::clock();
    double local=0,local2=0,peak=0;
    for(int k=0;k<=count;k++){
        if(k){
            if((k-1)%(freq*25)==0){
                const auto initial=x;
                auto a=initial,b=initial;
                x.step(h,rough,fine);
                a.step(h,rough+3,fine+3);
                b.step(h/2,rough+3,fine+3);b.step(h/2,rough+3,fine+3);
                local=std::max(local,error(a,x));
                local2=std::max(local2,error(a,b));
                peak=std::max(peak,std::max(local,local2));
            }else x.step(h,rough,fine);
        }
        double s[55];
        s[0]=double(k);
        x.read(s+1);
        info.add(turn,observe(s+1),k);
        if(k%freq==0){
            const int year=k/freq;
            put(annual,s,55);
            if(year%250==0||year==years){
                put(high,s,1);
                for(const auto& z:{x.q,x.v})for(const auto& p:z){
                    double pair[]{p.a,p.b};
                    put(high,pair,2);
                }
            }
            if(k&&year%25==0)info.write(extrema,k);
            if(k&&(year%1000==0||year==years)){
                for(auto file:{annual,extrema,turn,high})require(!std::fflush(file),"flush data");
                double sec=(std::clock()-t)/double(CLOCKS_PER_SEC);
                std::printf("%d | switches %d iteration %.6g step %.6g peak %.6g | %.3fs %.3f us/tick\n",
                    year,info.cumulative,local,local2,peak,sec,sec*1.e6/k);
                require(std::fflush(stdout)==0,"flush status"); local=local2=0;
            }
        }
    }
    for(auto file:{annual,extrema,turn,high})require(!std::fclose(file),"close data");
    return 0;
}
}

int main(int argc,char** argv){
    try{
        require(argc==6,"expected OUTPUT_DIRECTORY YEARS FREQUENCY ROUGH FINE or --test STEPS FREQUENCY ROUGH FINE");
        const int n=std::atoi(argv[2]),f=std::atoi(argv[3]);
        const int r=std::atoi(argv[4]),m=std::atoi(argv[5]);
        require(n>=1&&m>=1&&r>=1&&f>=64&&std::has_single_bit(unsigned(f)),"invalid parameters");
        if(std::string(argv[1])=="--test")return test(n,f,r,m);
        return run(argv[1],n,f,r,m);
    }catch(const std::exception& e){std::fprintf(stderr,"%s\n",e.what());return 2;}
}
