#pragma once
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <limits>
#include <type_traits>

// Real stores a signed 192-bit integer in two's complement, scaled by 2^-160.
// Mat stores a signed 128-bit integer, scaled by 2^-96. All right shifts on
// signed integers are floors (C++20). Products discard < 5 and < 2 ulps,
// respectively. Integer guard proofs and convolution ranges are in PROOF.md.
using u64=std::uint64_t;
using i64=std::int64_t;
using u128=__uint128_t;
using i128=__int128_t;
using Mat=i128;
static u64 current_step=0;
[[noreturn]] inline void die(const char* msg,int line) {
    std::fprintf(stderr,"CHECK FAILED at step %llu, line %d: %s\n",
                  (unsigned long long)current_step,line,msg);
    std::exit(1);
}
#define CHECK(t) do { if(!(t)) die(#t,__LINE__); } while(0)

struct Real { u128 lo; i64 hi; };
inline Real make_real(i64 a,u64 b,u64 c) { return {(u128(b)<<64)|c,a}; }
inline Real whole(int a) { return {0,i64(a)*(i64(1)<<32)}; }
inline Real operator+(Real x,Real y) {
    u128 l=x.lo+y.lo;
    return {l,x.hi+y.hi+(l<x.lo)};
}
inline Real operator-(Real x,Real y) {
    return {x.lo-y.lo,x.hi-y.hi-(x.lo<y.lo)};
}
inline Real operator-(Real x) { return Real{}-x; }
inline Real operator>>(Real x,unsigned k) {
    return {(x.lo>>k)|(u128(x.hi)<<(128-k)),x.hi>>k};
}
inline bool operator<(Real x,Real y) {
    return x.hi<y.hi || (x.hi==y.hi && x.lo<y.lo);
}
inline bool small(Real x,int bits) {
    // Strict absolute error less than 2^(-bits), 33 <= bits <= 160.
    u128 cut=u128(1)<<(160-bits);
    return x.hi==0 ? x.lo<cut : (x.hi==-1 && x.lo>u128(0)-cut);
}
inline bool within(Real x,int n) {
    i64 b=i64(n)*(i64(1)<<32);
    return x.hi>=-b && x.hi<b;
}
inline Real times(Real x,int k) {
    // k nonnegative
    u128 w=(x.lo>>64)*k+((u128(u64(x.lo))*k)>>64);
    return {x.lo*k,x.hi*k+i64(w>>64)};
}
inline Real mul(Real x,Real y) {
    i64 a=x.hi,d=y.hi;
    u64 b=x.lo>>64,c=x.lo,e=y.lo>>64,f=y.lo;
    i128 p=i128(a)*e+i128(d)*b;
    i128 q=i128(a)*f+i128(d)*c;
    i128 w=(i128(u64(p))<<32)+(q>>32)+i128((u128(b)*e)>>32)
           +i128((u128(b)*f)>>96)+i128((u128(c)*e)>>96);
    i128 t=i128(a)*d+(p>>64)+(w>>96);
    return {(u128(t)<<96)|(u128(w)&((u128(1)<<96)-1)),i64(t>>32)};
}
inline Mat narrow(Real x) {
    return Mat((u128(x.hi)<<64)|(x.lo>>64));
}
inline Mat mul(Mat x,Mat y) {
    i64 a=x>>64,c=y>>64;
    u64 b=x,d=y;
    return i128(a)*c*(i128(1)<<32)+((i128(a)*d+i128(c)*b)>>32)
           +i128((u128(b)*d)>>96);
}
inline bool within(Mat a,int b) {
    return a>=-i128(b)*(i128(1)<<96) && a<i128(b)*(i128(1)<<96);
}
inline bool small(Mat a,int bits) {
    return -(i128(1)<<(96-bits))<a && a<(i128(1)<<(96-bits));
}
inline double to_d(Real x) { return double(narrow(x))*0x1p-96; }
inline double to_d(Mat x) { return double(x)*0x1p-96; }
inline double to_d(double x) { return x; }
inline Real from_d(double x) {
    CHECK(std::isfinite(x) && std::abs(x)<1.0e6);
    Mat m=Mat(x*0x1p96);
    return {u128(m)<<64,i64(m>>64)};
}
inline Real invint(int k) {
    // floor(2^160/k) for k>=1
    u64 q=(u64(1)<<32)/k, r=(u64(1)<<32)%k;
    u128 z=u128(r)<<64;
    return make_real(i64(q),u64(z/k),u64(((z%k)<<64)/k));
}
inline double mul(double x,double y) { return x*y; }
inline double times(double x,int k) { return x*k; }
inline double narrow(double x) {return x;}
inline Mat times(Mat x,int k) {return x*k;}
#include "initial.h"
using std::abs;
constexpr int BODIES=9, N=27, K=54, EDGES=45;
inline Real ab(Real x){return x.hi<0?-x:x;}
inline Mat ab(Mat x){return x<0?-x:x;}
inline Real operator*(Real x, Real y){return mul(x,y);}
inline Real &operator+=(Real& x,Real y){ x=x+y;return x;}
inline Real &operator-=(Real& x,Real y){ x=x-y;return x;}
inline bool positive(Real x){return Real{}<x;}
inline double magnitude(Real x) {return to_d(ab(x));}
inline double magnitude(Mat x) {return to_d(ab(x));}
// Ticks in one year and powers in the local parameter u = (t - t_j) / dt.
constexpr int STEPS=128;
inline int LOGH=2;   // set exactly once before each proposed step
#ifndef STATE_DEG
#define STATE_DEG 70
#endif
#ifndef FRAME_DEG
#define FRAME_DEG 40
#endif
constexpr int P=STATE_DEG, M=FRAME_DEG;
struct Edge {
    int i,j;   // j=9 denotes Sun
};
constexpr Edge edge(int l){
    if(l<BODIES) return {l,BODIES};
    l-=BODIES;
    for(int i=0;i<BODIES;++i) for(int j=i+1;j<BODIES;++j) if(l--==0)return {i,j};
    return {-1,-1};
}
inline int symidx(int i,int j){if(j<i)std::swap(i,j);return 3*i-(i*(i-1))/2+j-i;}


// Actual limits always in [32,P] and [17,M].
inline int pe=P,me=M;
static_assert(P==66 && M==36);
inline bool shorten=true;
#ifndef SELECTOR
#define SELECTOR 140
#endif
#ifndef GUARD_M
#define GUARD_M 3
#endif
