// Floating-point million-year feasibility survey. No interval arithmetic.
// Coordinates are Jacobi internally and heliocentric on output. The column
// variables follow the differential of precisely the same split flows.
// The ABA1064 constants are from Blanes et al. (2013), Table 3,
// https://arxiv.org/pdf/1208.0689#page=12 . Their A is the Kepler drift.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <limits>
#include <type_traits>
#include <stdexcept>
#include <string>

namespace {
using T = long double;
static_assert(std::numeric_limits<T>::digits>=64);
constexpr int planets=9, n=54, ld=56;
constexpr T drift_weights[] = {
  0.03809449742241219545697532230863756534L,
  0.14529871611691374929402007266066374974L,
  0.20762769572554125071620561132498820652L,
  0.43590970365152615922315486240106518440L,
 -0.65386122583278670938071173739070941200L};
constexpr T kick_weights[] = {
  0.09585888083707521061077150377145884777L,
  0.20444615314299878068050778391643447798L,
  0.21707034797899110171433859243063367145L,
 -0.01737538195906509300561788011852699720L};
void require(bool ok,const char* why){if(!ok) throw std::runtime_error(why);}
struct alignas(64) Row { double y[ld]{}; };
struct C {
    T x[3]{};
    Row d[3];
    void add(const C& b,T t){
        for(int i=0;i<3;i++){
            x[i]+=t*b.x[i];
            for(int j=0;j<ld;j++)d[i].y[j]+=double(t)*b.d[i].y[j];
        }
    }
    void sub(const C& a,const C& b){
        for(int i=0;i<3;i++){
            x[i]=a.x[i]-b.x[i];
            for(int j=0;j<ld;j++)d[i].y[j]=a.d[i].y[j]-b.d[i].y[j];
        }
    }
    template<bool both> void force(C& w,const C& r,T mine,T other){
        T s=0;
        for(auto t:r.x)s+=t*t;
        require(s>0,"zero separation");
        T u=1/s;
        mine*=u*std::sqrt(u);
        other*=u*std::sqrt(u);
        for(int k=0;k<3;k++){
            x[k]+=mine*r.x[k];
            if constexpr(both)w.x[k]+=other*r.x[k];
        }
        const double a=double(mine),b=double(other),g=double(-3*u);
        const double X=double(r.x[0]),Y=double(r.x[1]),Z=double(r.x[2]);
        for(int j=0;j<ld;j++){
            double c=g*(X*r.d[0].y[j]+Y*r.d[1].y[j]+Z*r.d[2].y[j]);
            for(int k=0;k<3;k++){
                double v=r.d[k].y[j]+double(r.x[k])*c;
                d[k].y[j]+=a*v;
                if constexpr(both)w.d[k].y[j]+=b*v;
            }
        }
    }
};

struct Flow {
    C q[planets],v[planets];
    T g[planets+1]{},mass[planets]{},ratio[planets]{};
    void start(FILE* f){
        for(auto& u:g)require(std::fscanf(f,"%Lf",&u)==1 && u>0,"gravitational parameter");
        T s=g[0];
        for(int i=0;i<planets;i++){
            s+=g[i+1];mass[i]=s;ratio[i]=g[i+1]/s;
        }
        for(int t=0;t<2;t++){
            auto r=t?v:q;
            C center;
            for(int i=0;i<planets;i++){
                for(int k=0;k<3;k++){
                    require(std::fscanf(f,"%Lf",&r[i].x[k])==1,"state");
                    for(int j=0;j<n;j++)
                        require(std::fscanf(f,"%lf",&r[i].d[k].y[j])==1,"columns");
                }
                r[i].add(center,-1);
                center.add(r[i],ratio[i]);
            }
        }
        char c;
        require(std::fscanf(f," %c",&c)==EOF && !std::ferror(f),"input end");
    }
    void kick(T dt){
        C a[planets+1],pos[planets+1],center,d;
        for(int i=0;i<planets;i++){
            pos[i+1]=center;
            pos[i+1].add(q[i],1);
            center.add(q[i],ratio[i]);
            for(int j=0;j<=i;j++){
                d.sub(pos[i+1],pos[j]);
                a[i+1].force<true>(a[j],d,-g[j],g[i+1]);
            }
        }
        center=a[0];
        for(int i=0;i<planets;i++){
            d.sub(a[i+1],center);
            center.add(d,ratio[i]);
            // Subtract the Kepler acceleration of this Jacobi coordinate.
            d.force<false>(a[0],q[i],mass[i],0);
            v[i].add(d,dt);
        }
    }
    void drift(T dt){
        for(int i=0;i<planets;i++){
            auto& a=q[i];auto& b=v[i];
            const T gm=mass[i];
            T r2=0,v2=0,xv=0;
            for(int k=0;k<3;k++){
                r2+=a.x[k]*a.x[k]; v2+=b.x[k]*b.x[k]; xv+=a.x[k]*b.x[k];
            }
            const T ir=1/std::sqrt(r2), alpha=2*ir-v2/gm;
            require(alpha>0,"unbound Kepler substep");
            const T u=std::sqrt(gm*alpha), freq=alpha*u, M=dt*freq;
            const T ar=alpha/ir,ec=1-ar,es=xv*(u/gm);
            T X=M/ar,sn=0,cm=0,rr=0;
            for(int j=0;j<12;j++){
                T s=std::sin(X/2),c=std::cos(X/2);
                sn=2*s*c;cm=-2*s*s;rr=ar-ec*cm+es*sn;
                T change=((X-M)-ec*sn-es*cm)/rr;
                if(std::abs(change)<=4*std::numeric_limits<T>::epsilon()*std::abs(X))break;
                require(j<11,"Kepler iteration");
                X-=change;
            }
            const T iv=1/rr;
            const T f=cm/ar, g0=(sn-X)/freq,g1=dt+g0, h=-u*sn*ir*iv, p=cm*iv;
            const T c=1+cm, lx=(ec*sn+es*c)*iv;
            // Keep the 54-column loop entirely in double precision for SIMD.
            const double i2=1/double(r2),ia=-2/double(alpha),u1=double(ir),
                         m=1/double(gm),es1=double(es/2),su=double(u/gm),
                         ar1=double(-ar),iv1=double(iv),m1=double(1.5L*M),
                         sn1=double(sn),cm1=double(cm),c1=double(-c),lx1=double(lx),
                         f1=double(f),f2=double(-sn/ar),g2=double(cm/freq),
                         g3=double(1.5L*g0),g4=double(g1),h1=double(h),
                         h2=double(-u*c*ir*iv),p1=double(p),p2=double(-sn*iv);
            double x[3],w[3];
            for(int k=0;k<3;k++){x[k]=double(a.x[k]);w[k]=double(b.x[k]);}
            for(int j=0;j<ld;j++){
                double dr=0,dv=0,dw=0;
                for(int k=0;k<3;k++){
                    const double dx=a.d[k].y[j],du=b.d[k].y[j];
                    dr+=x[k]*dx; dv+=w[k]*du;dw+=x[k]*du+w[k]*dx;
                }
                const double lr=dr*i2, la=ia*(u1*lr+dv*m);
                const double dec=ar1*(lr+la),des=dw*su+es1*la;
                const double dX=iv1*(m1*la+sn1*dec+cm1*des);
                const double lrad=iv1*(c1*dec+sn1*des)+lx1*dX;
                const double df=f2*dX-f1*(lr+la),dg=g2*dX-g3*la;
                const double dh=h2*dX+h1*(.5*la-lr-lrad),dp=p2*dX-p1*lrad;
                for(int k=0;k<3;k++){
                    const double dx=a.d[k].y[j],du=b.d[k].y[j];
                    a.d[k].y[j]+=f1*dx+g4*du+df*x[k]+dg*w[k];
                    b.d[k].y[j]+=h1*dx+p1*du+dh*x[k]+dp*w[k];
                }
            }
            for(int k=0;k<3;k++){
                const T xx=a.x[k],vv=b.x[k];
                a.x[k]+=f*xx+g1*vv;
                b.x[k]+=h*xx+p*vv;
            }
        }
    }
    void step(T dt){
        for(int i=0;i<8;i++){
            drift(dt*drift_weights[std::min(i,8-i)]);
            kick(dt*kick_weights[std::min(i,7-i)]);
        }
        drift(dt*drift_weights[0]);
    }
    void sample(double* x,Row* F) const{
        for(int t=0;t<2;t++){
            const auto r=t?v:q;
            C center;
            for(int i=0;i<planets;i++){
                for(int k=0;k<3;k++){
                    int l=27*t+3*i+k;
                    x[l]=double(r[i].x[k]+center.x[k]);
                    for(int j=0;j<ld;j++)
                        F[l].y[j]=r[i].d[k].y[j]+center.d[k].y[j];
                }
                center.add(r[i],ratio[i]);
            }
        }
    }
};

double inverse_norm(const Row* F){
    // Pivoted elimination in double precision for screening only.
    Row a[n],b[n];
    for(int i=0;i<n;i++){a[i]=F[i];b[i].y[i]=1;}
    for(int j=0;j<n;j++){
        int k=j;
        for(int i=j+1;i<n;i++)if(std::abs(a[i].y[j])>std::abs(a[k].y[j]))k=i;
        std::swap(a[k],a[j]);std::swap(b[k],b[j]);
        const double inv=1/a[j].y[j];
        require(std::isfinite(inv),"singular frame");
        for(int l=0;l<ld;l++){a[j].y[l]*=inv;b[j].y[l]*=inv;}
        for(int i=j+1;i<n;i++){
            const double c=a[i].y[j];
            for(int l=0;l<ld;l++){a[i].y[l]-=c*a[j].y[l];b[i].y[l]-=c*b[j].y[l];}
        }
    }
    double v=0;
    for(int j=n-1;j>=0;j--){
        for(int i=0;i<j;i++)
            for(int l=0;l<ld;l++)b[i].y[l]-=a[i].y[j]*b[j].y[l];
        double d=0;
        for(int l=0;l<n;l++)d+=std::abs(b[j].y[l]);
        require(std::isfinite(d),"inverse overflow");
        v=std::max(v,d);
    }
    return v;
}

double forward_norm(const Row* F){
    double v=0;
    for(int i=0;i<n;i++){
        double d=0;
        for(int l=0;l<n;l++)d+=std::abs(F[i].y[l]);
        require(std::isfinite(d),"frame overflow");
        v=std::max(v,d);
    }
    return v;
}
void put(FILE* f,const double* v,size_t k){
    require(std::fwrite(v,sizeof(double),k,f)==k,"write");
}
struct Sample {
    double tick{}, x[n]{};
    Row F[n];
    void save(FILE* f)const{
        put(f,&tick,1); put(f,x,n);
        for(auto& row:F)put(f,row.y,n);
    }
};
constexpr int metrics=7;
struct Tests{
    double mx[metrics]{},time[metrics]{};
    void start(){
        std::fill_n(mx,metrics,-std::numeric_limits<double>::infinity());
    }
    void test(int i, double value,const Sample& u,Sample* best){
        if(value>mx[i]){
            mx[i]=value;
            time[i]=u.tick;
            if(best)best[i]=u;
        }
    }
    void save(FILE* f,double last){
        put(f,&last,1);put(f,mx,metrics);put(f,time,metrics);
        start();
    }
};

FILE* output(const std::string& path, const char* name){
    auto f=std::fopen((path+"/"+name).c_str(),"wbx");
    require(f,"output path exists or cannot be opened");
    return f;
}
int run(const char* input,const std::string& path,int start,int stop,int freq,int jump,int interval) {
    require(start>=0 && start<stop && stop<=10000000 && freq>=16 && freq<=1024 &&
        jump>0 && freq%jump==0 && interval>0 && interval<=5000,"clock arguments");
    T da=0,db=0;
    for(int i=0;i<9;i++)da+=drift_weights[std::min(i,8-i)];
    for(int i=0;i<8;i++)db+=kick_weights[std::min(i,7-i)];
    require(std::abs(da-1)<1e-18L && std::abs(db-1)<1e-18L,"weights");
    Flow system;
    auto f=std::fopen(input,"r");require(f,"input");system.start(f);std::fclose(f);
    auto grid=output(path,"orbit.f64"),knots=output(path,"frames.f64"),
         blocks=output(path,"blocks.f64"),events=output(path,"extremes.f64");
    Tests shortTerm,span;shortTerm.start();span.start();
    Sample u,best[metrics];
    const auto t0=std::clock();
    const long long origin=1LL*freq*start,total=1LL*freq*(stop-start);
    for(long long l=0;l<=total;l++){
        if(l)system.step(32.L/freq);
        u.tick=double(origin+l);
        system.sample(u.x,u.F);
        const auto x=u.x;
        double sun=1.e6,pair=1.e6,dist=0,speed=0,outer=0;
        for(int i=0;i<planets;i++){
            double s=0;
            for(int k=0;k<3;k++){
                s+=x[3*i+k]*x[3*i+k];
                speed=std::max(speed,std::abs(x[27+3*i+k]));
            }
            sun=std::min(sun,s);
            dist=std::max(dist,s);
            for(int j=0;j<i;j++){
                double v=0;
                for(int k=0;k<3;k++){double d=x[3*i+k]-x[3*j+k];v+=d*d;}
                pair=std::min(pair,v);
                if(j==7 && i==8)outer=v;
            }
        }
        require(sun>0 && pair>0 && outer>0 && dist<1.e6 && speed<16,"coordinate bounds");
        auto note=[&](int i,double value){
            shortTerm.test(i,value,u,nullptr);span.test(i,value,u,best);
        };
        note(0,forward_norm(u.F));
        if(l%jump==0)note(1,inverse_norm(u.F));
        note(2,-std::sqrt(sun));note(3,-std::sqrt(pair));note(4,std::sqrt(dist));
        note(5,speed);note(6,-std::sqrt(outer));
        if(l%freq)continue;
        int y=int(l/freq);
        if(y%5==0||l==total){put(grid,&u.tick,1);put(grid,x,n);}
        if(l && (y%25==0||l==total))shortTerm.save(blocks,u.tick);
        if(y%250==0||l==total){
            u.save(knots);
            require(!std::fflush(knots)&&!std::fflush(grid)&&!std::fflush(blocks),"sync outputs");
        }
        if(l && (y%interval==0||l==total)){
            for(auto& p:best)p.save(events);
            require(!std::fflush(events),"sync events");
            double seconds=double(std::clock()-t0)/CLOCKS_PER_SEC;
            std::printf("%d | F %.7g P %.7g sun %.8g pair %.8g radius %.8g speed %.7g NP %.8g | %.3fs %.3f us/tick\n",
                start+y,span.mx[0],span.mx[1],-span.mx[2],-span.mx[3],span.mx[4],span.mx[5],-span.mx[6],
                seconds,1e6*seconds/l);
            std::fflush(stdout);
            span.start();
        }
    }
    for(auto out:{knots,blocks,grid,events})require(!std::fclose(out),"close");
    return 0;
}
}
int main(int argc,char** argv){
    try{
        require(argc==8,"usage: survey input.txt new_folder first last ticks_per_year inverse_stride window_years");
        return run(argv[1],argv[2],std::stoi(argv[3]),std::stoi(argv[4]),std::stoi(argv[5]),
            std::stoi(argv[6]),std::stoi(argv[7]));
    } catch(const std::exception& e){std::fprintf(stderr,"%s\n",e.what());return 2;}
}
