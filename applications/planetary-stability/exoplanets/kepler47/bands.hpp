#pragma once
// Uniform enclosures on an accepted interval. Coefficients are signed
// integers on a 2^-50 grid. The remainder is uniform in u in [0,1].
// The only floating-point proposal is for the polynomial inverse radius.
namespace ss {
struct Tube {
    static constexpr int d=10;
    static constexpr i64 one=i64(1)<<50;
    i64 c[d+1]{},e=0;
    static i64 clip(i128 n){
        CHECK(n>-(i128(1)<<61)&&n<(i128(1)<<61));
        return i64(n);
    }
    static Tube scalar(i64 x){Tube a; a.c[0]=x;return a;}
    i64 tail()const{
        i128 t=e;for(int i=1;i<=d;i++)t+=std::abs(c[i]);
        CHECK(t>=0);return clip(t);
    }
    i64 size()const{return clip(i128(std::abs(c[0]))+tail());}
    i64 lo()const{return c[0]-tail();}
    i64 hi()const{return c[0]+tail();}
    i64 at_end()const{
        size();
        i128 s=0;for(auto x:c)s+=x;
        return clip(s);
    }
    Tube operator+(const Tube& b)const{
        Tube r;for(int i=0;i<=d;i++) r.c[i]=clip(c[i]+b.c[i]);
        r.e=clip(e+b.e);return r;
    }
    Tube operator-(const Tube& b)const{
        Tube r;for(int i=0;i<=d;i++) r.c[i]=clip(c[i]-b.c[i]);
        r.e=clip(e+b.e);return r;
    }
    Tube operator*(const Tube& b)const{
        // |a|_1 and |b|_1 including e are below 2^61.
        const i64 a1=size(),b1=b.size();
        i128 rem=i128(a1)*b.e+i128(b1-b.e)*e;
        i128 t[d+1]{};
        i64 suffix=0;
        for(int i=0;i<=d;i++){
            if(i)suffix+=std::abs(b.c[d+1-i]);
            rem+=i128(std::abs(c[i]))*suffix;
            for(int j=0;j<=d-i;j++)t[i+j]+=i128(c[i])*b.c[j];
        }
        Tube r;for(int i=0;i<=d;i++)r.c[i]=clip(t[i]>>50);
        r.e=clip((rem>>50)+d+2);
        return r;
    }
    Tube sq()const{return *this * *this;}
    Tube inverse_radius()const{
        CHECK(lo()>=one/16);
        // Advice only. Verify S*r^2 directly.
        double a[d+1]{},s[d+1]{};
        for(int i=0;i<=d;i++)s[i]=double(c[i])*0x1p-50;
        a[0]=1/std::sqrt(s[0]);
        for(int n=1;n<=d;n++){
            double t=0;
            for(int j=1;j<=n;j++)t+=(2*n-j)*s[j]*a[n-j];
            a[n]=-t/(2*n*s[0]);
        }
        Tube r;for(int i=0;i<=d;i++){
            CHECK(std::isfinite(a[i])&&std::abs(a[i])<64);
            r.c[i]=i64(a[i]*0x1p50);
        }
        CHECK(r.lo()>0);
        auto err=(scalar(one)-(*this)*r.sq()).size();
        r.e=clip(4*i128(err));return r;
    }
    static Tube path(const Nominal& p,int i,int deriv){
        Tube r;
        // Sixteen grid units cover 10^-14, each floor costs at most one.
        i128 t=16+P+3;
        for(int n=0;n<=P+2-deriv;n++){
            Mat x=narrow(p.x[n+deriv][i]);
            CHECK(within(x,n==0&&!deriv?64:1));
            const Mat z=deriv?x*((n+1)*(1<<LOGH)):x;
            const i64 w=clip(z>>46);
            if(n<=d)r.c[n]=w; else t+=std::abs(w);
        }
        r.e=clip(t);return r;
    }
};
constexpr int channels=7;
constexpr int elements_n=channels*BODIES;
struct Bands {
    i64 mn[elements_n],mx[elements_n];
    u64 turns[BODIES]{};
    Bands(){for(int i=0;i<elements_n;i++){mn[i]=INT64_MAX;mx[i]=INT64_MIN;}}
    void note(int i,const Tube& t){
        mn[i]=std::min(mn[i],t.lo());mx[i]=std::max(mx[i],t.hi());
    }
    void enclose(const Nominal& p){
        auto w=Tube::scalar(bary_weight);w.e=1;
        Tube q0[3],v0[3];
        for(int j=0;j<BODIES;j++){
            Tube q[3],v[3],h[3],S,V,H;
            for(int k=0;k<3;k++){
                q[k]=Tube::path(p,3*j+k,0);v[k]=Tube::path(p,3*j+k,1);
                if(!j){q0[k]=w*q[k];v0[k]=w*v[k];}
                else {q[k]=q[k]-q0[k];v[k]=v[k]-v0[k];}
                S=S+q[k].sq();V=V+v[k].sq();
            }
            for(int k=0;k<3;k++){
                int a=(k+1)%3,b=(k+2)%3;
                h[k]=q[a]*v[b]-q[b]*v[a];
                H=H+h[k].sq();
            }
            Tube g=Tube::scalar(inverse_mu[j]);g.e=1;
            Tube r=S.inverse_radius(), I=r+r-V*g, ecc=Tube::scalar(Tube::one)-H*(I*g);
            CHECK(h[2].lo()>0&&I.lo()>0);
            const auto idx=channels*j;
            note(idx,S);note(idx+1,I);note(idx+2,ecc);note(idx+3,h[2]);
            note(idx+4,h[0].sq()+h[1].sq());note(idx+5,q[2]);note(idx+6,V);
            // Each arc lies in an open coordinate half-plane. It crosses
            // the positive x ray iff y goes from negative to positive there.
            const auto& x=q[0];const auto& y=q[1];
            CHECK(x.lo()>0||x.hi()<0||y.lo()>0||y.hi()<0);
            CHECK(std::abs(y.c[0])>y.e&&std::abs(y.at_end())>y.e);
            if(y.c[0]<0 && y.at_end()>0) {CHECK(x.lo()>0);turns[j]++;}
        }
    }
};
}
