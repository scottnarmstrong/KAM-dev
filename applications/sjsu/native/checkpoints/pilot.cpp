// Mixed-precision Taylor pilot for the planar problem. No validation claims.
// The state has 96 fractional bits for the lowest orders only. High powers
// and the whole variational equation use ordinary binary64 arithmetic.
#include "step.hpp"
#include <cinttypes>
#include <ctime>
#include <cstring>

#ifndef LOW
#define LOW 6
#endif
#ifndef DEG
#define DEG 22
#endif
#ifndef VAR
#define VAR 17
#endif
#ifndef HALF
#define HALF 0
#endif
#ifndef CARRY
#define CARRY 1
#endif

namespace {
constexpr int T=LOW, P=DEG, M=VAR, shift=(HALF?1:2), ticks=(1<<shift);
constexpr Mat U=Mat(1)<<96;
static_assert(T>=1 && T<P && M<P && M>0);
struct Pilot {
    Step<P,M> fast;
    Mat x[T+3][6], d[6][2][T+1], sq[6][T+1], w[6][T+1], rec[6];
    Mat gm,mu[3],ig[T+1],ia[T+1];
    double carry[2][6][12]{};
    double maxF=0;
    u64 peak=0;

    Pilot(){
        gm=narrow(init_m0[0]);
        for(int i=0;i<3;i++) mu[i]=narrow(init_ratios[i]);
        for(int i=0;i<N;i++) x[0][i]=narrow(init_q[i]),x[1][i]=narrow(init_v[i]);
        for(int i=0;i<=T;i++) ig[i]=U/std::max(1,2*i),ia[i]=U/((i+1)*(i+2));
    }

    void epoch(FILE* f){
        for(int i=0;i<K;i++) for(int j=0;j<K;j++){
            i64 z;
            CHECK(std::fscanf(f,"%" SCNd64,&z)==1);
            double a=double(z);
            fast.y[i/N][i%N][j]=a*0x1p-60;
            CHECK(std::abs(a)<0x1p62);
            if constexpr(CARRY) carry[i/N][i%N][j]=double(z-i64(a))*0x1p-60;
        }
    }

    void read(FILE* f,u64 year){
        u64 y;
        CHECK(std::fscanf(f," SNAP %" SCNu64,&y)==1 && y==year);
        for(int i=0;i<K;i++){
            u64 a,b;
            CHECK(std::fscanf(f," %16" SCNx64 "%16" SCNx64,&a,&b)==2);
            x[i/N][i%N]=Mat((u128(a)<<64)|b);
        }
        for(int i=0;i<K;i++) for(int j=0;j<K;j++){
            double& v=fast.y[i/N][i%N][j];
            CHECK(std::fscanf(f,"%la",&v)==1 && std::isfinite(v));
        }
        if constexpr(CARRY) for(auto& c:carry) for(auto& row:c) for(auto& v:row)
            CHECK(std::fscanf(f,"%la",&v)==1 && std::isfinite(v));
    }

    // Re-evaluate the low powers in fixed precision. Convert the resulting
    // coefficients once before generating higher ones with the ordinary pilot.
    void low(){
        for(int i=0;i<N;i++) CHECK(within(x[0][i],32) && within(x[1][i],5));
        for(int n=0;n<=T;n++){
            Mat acc[6]{};
            for(int e=0;e<6;e++){
                const int i=pi1[e],j=pi2[e];
                Mat s=0;
                for(int l=0;l<2;l++){
                    auto a=d[e][l];
                    a[n]=x[n][2*i+l]-(j==3?0:x[n][2*j+l]);
                    Mat z=0;
                    for(int k=0;k<(n+1)/2;k++) z+=mul(a[k],a[n-k]);
                    s+=2*z;
                    if(n%2==0) s+=mul(a[n/2],a[n/2]);
                }
                sq[e][n]=s;
                auto b=w[e];
                if(n==0){
                    CHECK(s>10*U && s<1024*U);
                    Mat f=from_d(1.0/std::sqrt(to_d(s)));
                    f=mul(f,3*U-mul(s,mul(f,f)))>>1;
                    f=mul(f,3*U-mul(s,mul(f,f)))>>1;
                    rec[e]=mul(f,f);
                    b[0]=mul(gm,mul(rec[e],f));
                }else{
                    Mat v=0;
                    for(int k=1;k<=n;k++)
                        v+=(2*n+k)*mul(sq[e][k],b[n-k]);
                    b[n]=-mul(mul(v,ig[n]),rec[e]);
                }
                for(int l=0;l<2;l++){
                    auto a=d[e][l];
                    Mat f=0;
                    for(int k=0;k<=n;k++) f+=mul(a[k],b[n-k]);
                    if(j==3){
                        acc[2*i+l]-=f;
                        Mat indirect=mul(mu[i],f);
                        for(int k=l;k<6;k+=2) acc[k]-=indirect;
                    }else{
                        acc[2*i+l]-=mul(mu[j],f);
                        acc[2*j+l]+=mul(mu[i],f);
                    }
                }
            }
            for(int l=0;l<6;l++) x[n+2][l]=mul(ia[n],acc[l]);
        }
        for(int i=0;i<N;i++) for(int n=0;n<=T+2;n++) fast.x[n][i]=to_d(x[n][i]);
        for(int e=0;e<6;e++){
            fast.recip[e]=to_d(rec[e]);
            for(int n=0;n<=T;n++){
                fast.ds[e][0][n]=to_d(d[e][0][n]);
                fast.ds[e][1][n]=to_d(d[e][1][n]);
                fast.s[e][n]=to_d(sq[e][n]);
                fast.w[e][n]=to_d(w[e][n]);
            }
        }
        fast.state_part(T+1);
    }

    static double add(double x,double a,double& e){
        if constexpr (CARRY) {
            double b=e+a;
            double sum=x+b,v=sum-x;
            e=(x-(sum-v))+(b-v);
            return sum;
        }
        return x+a;
    }

    template<int s>
    void step(){
        constexpr double h=double(s)/ticks;
        low(); fast.jacobians(); fast.transport();
        for(int i=0;i<N;i++){
            auto& o=fast.x;
            double a=o[P+2][i],b=(P+2)*a;
            for(int k=P+1;k>T+2;k--){
                a=o[k][i]+h*a;
                b=k*o[k][i]+h*b;
            }
            Mat q=from_d(a), v=from_d(b);
            for(int k=T+2;k>0;k--){
                q=x[k][i]+((s*q)>>shift);
                v=k*x[k][i]+((s*v)>>shift);
            }
            x[0][i]+=(s*q)>>shift;
            x[1][i]=v;
        }
        auto& y=fast.y;
        for(int i=0;i<N;i++){
            double q[K],v[K];
            for(int j=0;j<K;j++){
                q[j]=y[M+2][i][j];
                v[j]=(M+2)*q[j];
            }
            for(int k=M+1;k>=2;k--){
                for(int j=0;j<K;j++){
                    q[j]=y[k][i][j]+h*q[j];
                    v[j]=k*y[k][i][j]+h*v[j];
                }
            }
            for(int j=0;j<K;j++){
                double dx=h*(y[1][i][j]+h*q[j]);
                y[0][i][j]=add(y[0][i][j],dx,carry[0][i][j]);
                y[1][i][j]=add(y[1][i][j],h*v[j],carry[1][i][j]);
            }
        }
    }

    void measure(u64 tick){
        for(int i=0;i<K;i++){
            auto& row=fast.y[i/N][i%N];
            double z=0;
            for(double f:row) z+=std::abs(f);
            CHECK(z<1.0e6);
            if(z>maxF){maxF=z;peak=tick;}
        }
    }

    void record(u64 t){
        std::printf("SNAP %" PRIu64,t);
        for(int i=0;i<K;i++){
            Mat r=x[i/N][i%N];
            std::printf(" %016" PRIx64 "%016" PRIx64,u64(r>>64),u64(r));
        }
        for(int i=0;i<K;i++) for(double z:fast.y[i/N][i%N]) std::printf(" %a",z);
        if constexpr(CARRY) for(auto& c:carry) for(auto& row:c) for(auto z:row)
            std::printf(" %a",z);
        std::printf("\n");
    }
};

template<int s>
void run(Pilot& p,u64 start,u64 years,u64 span){
    auto before=std::clock();
    p.measure(ticks*start);
    p.record(start);
    for(u64 i=1;i<=years*ticks;i++){
        current_step=ticks*start+i;
        p.step<s>();
        p.measure(current_step);
        if(i%(span*ticks)==0) p.record(current_step/ticks);
    }
    const double sec=(std::clock()-before)/double(CLOCKS_PER_SEC);
    std::printf("END %" PRIu64 " %.17g %" PRIu64 " %.6f\n",start+years,p.maxF,p.peak,sec);
    std::fprintf(stderr,"%+lld..%+lld yr, %.6f CPU s, %.3f us/yr, max row %.7g at %.2f\n",
       s*(long long)start,s*(long long)(start+years),sec,1.0e6*sec/years,p.maxF,s*double(p.peak)/ticks);
}
}

int main(int argc,char**argv){
    CHECK(argc==6);
    int s=std::atoi(argv[1]);
    u64 start=std::strtoull(argv[2],nullptr,10),years=std::strtoull(argv[3],nullptr,10),
        span=std::strtoull(argv[4],nullptr,10);
    CHECK((s==1||s==-1) && start<=10000000000ULL && years>=1 && years<=10000000000ULL-start &&
          span>=1 && span<=years && years%span==0);
    static Pilot p;
    FILE* f=std::fopen(argv[5],"r");
    CHECK(f);
    if(start) p.read(f,start); else p.epoch(f);
    CHECK(!std::fclose(f));
    std::printf("PILOT %d %" PRIu64 " %" PRIu64 " %" PRIu64 " %d %d %d %d %d\n",
                s,start,start+years,span,T,P,M,ticks,CARRY);
    if(s==1) run<1>(p,start,years,span); else run<-1>(p,start,years,span);
    CHECK(!std::ferror(stdout));
}
