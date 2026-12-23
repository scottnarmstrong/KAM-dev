#pragma once
#include "transport.hpp"
// Outward bounds for sum_{i+j>p}|a_i b_j|. A common envelope by degree
// over all edges of a group is enough. In the 96-bit tests include the
// untruncated nominal polynomial in every identity.
namespace ss {
constexpr Mat U=Mat(1)<<96;
inline double real_double(Real x){Real y=ab(x);return (double(y.hi)*0x1p-32+double(y.lo)*0x1p-160)*(x.hi<0?-1:1);}
inline Real top(Real x,Real y){return x<y?y:x;}
template<class T,int n,int m>
inline T tail(const T (&a)[n], const T (&b)[m],int p){
    T r{},sum{};
    int i=m;
    for(int k=0;k<n;k++){
        while(i>0 && k+i-1>p)sum+=b[--i];
        if constexpr(std::is_same_v<T,Real>) r+=mul(sum,a[k])+Real{5,0};
        else r+=mul(sum,a[k])+2;
    }
    return r;
}
struct Record {
    Real s{},w{},g{};
    Mat r{},wd{},h{},j{},t{},yj{},aj{};
    void display()const {
        std::printf("s %.2e w %.2e g %.2e r %.2e wd %.2e h %.2e j %.2e t %.2e yn %.2g an %.2g\n",real_double(s),real_double(w),real_double(g),to_d(r),to_d(wd),to_d(h),to_d(j),to_d(t),to_d(yj),to_d(aj));
    }
};
struct Majorant {
    Real dd[P+3]{},ss[P+1]{},ww[P+1]{};
    Mat rr[M+1]{},hh[M+1]{};
    void absorb(const Nominal& path,const Jacobian& a,int l){
        const auto& v=path.edges[l]; const auto &f=a.jac[l];auto [i,j]=edge(l);
        for(int k=0;k<=pe;k++){
            Real d=top(ab(v.d[0][k]),top(ab(v.d[1][k]),ab(v.d[2][k])));
            dd[k]=top(dd[k],d);
            ss[k]=top(ss[k],ab(v.s[k]));ww[k]=top(ww[k],ab(v.w[k]));
        }
        for(int k=pe+1;k<=pe+2;k++)for(int c=0;c<3;c++)
            dd[k]=top(dd[k],ab(j==BODIES?path.x[k][3*i+c]:path.x[k][3*i+c]-path.x[k][3*j+c]));
        for(int k=0;k<=me;k++) {
            rr[k]=std::max(rr[k],ab(f.R[k]));
            hh[k]=std::max({hh[k],ab(f.H[0][k]),ab(f.H[1][k]),ab(f.H[2][k])});
        }
    }
    void assess(Record& r)const{
        r.s=top(r.s,tail(dd,dd,pe));
        r.w=top(r.w,tail(ss,ww,pe));
        r.g=top(r.g,tail(dd,ww,pe));
        Mat dx[P+3],sx[P+1]; Mat wt=0;
        for(int n=0;n<=P+2;n++)dx[n]=narrow(dd[n])+1;
        for(int n=0;n<=P;n++){sx[n]=narrow(ss[n])+1;if(n>me)wt+=narrow(ww[n])+1;}
        r.wd=std::max(r.wd,wt);
        r.r=std::max(r.r,tail(sx,rr,me));
        r.h=std::max(r.h,tail(dx,rr,me));
        r.j=std::max(r.j,tail(dx,hh,me));
    }
};
struct Bounds {
    static constexpr int groups=4;
    Record r[groups]{};
    Real lower[EDGES],upper[EDGES]{};
    Bounds(){for(auto& x:lower)x=whole(8192);}
    bool compute(const Nominal& path,const Jacobian& a,const Tangent& t) {
        Majorant data[groups]{};
        for(int l=0;l<EDGES;l++){
            const int g=l==0?0:l<9?1:l<17?2:3;
            data[g].absorb(path,a,l);
            const auto &s=path.edges[l].s;
            Real sn{};
            for(int k=1;k<=pe;k++)sn+=ab(s[k]);
            if(!(times(sn,4)<times(s[0],3)))return false;
            const Real low=s[0]-sn;
            if(!(whole(l<BODIES?76:16)<times(low,1000)))return false;
            lower[l]=low<lower[l]?low:lower[l];
            upper[l]=top(upper[l],s[0]+sn);
        }
        for(int g=0;g<groups;g++)data[g].assess(r[g]);
        Mat yn[M+3]{},an[M+1]{},ys=0,as=0;
        for(int n=0;n<=me+2;n++){
            Mat yy=0,aa=0;
            for(int i=0;i<N;i++){
                for(int j=0;j<K;j++)yy=std::max(yy,ab(t.y[n][i][j]));
                if(n<=me)for(int j=0;j<N;j++)aa=std::max(aa,ab(a.A[n][i][j]));
            }
            yn[n]=yy;ys+=yy;if(n<=me){an[n]=aa;as+=aa;}
        }
        r[0].yj=std::max(r[0].yj,ys);r[0].aj=std::max(r[0].aj,as);
        r[0].t=std::max(r[0].t,tail(an,yn,me));
        if(!small(r[0].t,65)||r[0].yj>=8*U||r[0].aj>=64*U)return false;
        for(int g=0;g<groups;g++){
            bool star=g<2;
            auto& v=r[g];
            if(!(small(v.s,132)&&small(v.w,star?128:119)&&small(v.g,star?128:119)))return false;
            if(!(small(v.r,star?69:60)&&small(v.wd,star?69:60)&&small(v.h,star?77:68)&&small(v.j,star?69:60)))return false;
        }
        return true;
    }
    bool add(const Nominal& path,const Jacobian& a,const Tangent& t) {
        CHECK(pe>=32 && pe<=P && me>=17 && me<=M && me<=pe);
        Bounds cur;
        if(!cur.compute(path,a,t))return false;
        // For each shortened degree, keep also the stronger integrated
        // convention used by integrated.py. (P+2)/(pe+2) and (M+2)/(me+2)
        // are at most two.
        for(int g=0;g<groups;g++){
            bool star=g<2;
            auto v=cur.r[g];
            if(pe<P){
                v.s+=v.s;v.w+=v.w;v.g+=v.g;
                if(!(small(v.s,132)&&small(v.w,star?128:119)&&small(v.g,star?128:119)))return false;
            }
            if(me<M){
                v.t+=v.t;
                if(!small(v.t,65))return false;
            }
            auto &o=r[g];
            o.s=top(o.s,v.s);o.w=top(o.w,v.w);o.g=top(o.g,v.g);
            o.r=std::max(o.r,v.r);o.wd=std::max(o.wd,v.wd);
            o.h=std::max(o.h,v.h);o.j=std::max(o.j,v.j);
            o.t=std::max(o.t,v.t);o.yj=std::max(o.yj,v.yj);o.aj=std::max(o.aj,v.aj);
        }
        for(int k=0;k<EDGES;k++){
            lower[k]=lower[k]<cur.lower[k]?lower[k]:cur.lower[k];
            upper[k]=top(upper[k],cur.upper[k]);
        }
        return true;
    }
    void display()const{
        for(auto& c:r)c.display();
        for(int k=0;k<EDGES;k++)std::printf(" %.5g",std::sqrt(real_double(lower[k])));
        std::puts("");
    }
};
}
