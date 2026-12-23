#pragma once
#include "fixed.hpp"
namespace ss {
// A, B and C are balanced digits on 2^-50, 2^-110, 2^-160 grids.
// The two leading digits vanish exactly for many high-degree coefficients.
struct Digits {
    i64 a[P+1],b[P+1],c[P+1];
    int na,nb;
    void put(int n,Real x){
        if(!n){na=nb=-1;}
        u128 v=x.lo+(u128(1)<<49);
        i64 az=i64((u64(x.hi+(v<x.lo))<<18)+u64((v+(u128(1)<<109))>>110));
        if((v+(u128(1)<<109))<v)az+=i64(1)<<18;
        a[n]=az;
        b[n]=i64(u64(v>>50)<<4)>>4;
        c[n]=i64(u64(x.lo)<<14)>>14;
        if(az)na=n;
        if(b[n])nb=n;
    }
};
inline i128 dp(const i64* a,const i64* b,int l,int r){
    i128 z=0;
    for(int i=l;i<=r;i++)z+=i128(a[i])*b[-i];
    return z;
}
inline Real assemble(i128 e0,i128 e1,i128 e2,i128 e3) {
    // All intermediate additions here are modular. Recombine into 192 bits.
    i128 low=e1+(e2>>50)+(e3>>60);
    return Real{u128(e0)<<60,i64(e0>>68)}+Real{u128(low),i64(low>>127)};
}
template<bool same=false>
inline Real prod(const Digits& a,const Digits& b,int n,int first=0){
    int u=std::min(n,a.na),v=std::min(n,a.nb);
    int w=std::max(n-b.na,first),z=std::max(n-b.nb,first);
    i128 c0=dp(a.a,b.a+n,w,u);
    i128 c1=dp(a.a,b.b+n,z,u);
    i128 c2=dp(a.a,b.c+n,first,u);
    i128 c3=dp(a.b,b.b+n,z,v);
    if constexpr(same){
        c1+=c1;c2+=c2;
    }else{
        c1+=dp(a.b,b.a+n,w,v);
        c2+=dp(a.c,b.a+n,w,n);
    }
    return assemble(c0,c1,c2,c3);
}
}
