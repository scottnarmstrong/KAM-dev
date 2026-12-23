#pragma once
#include "jac.hpp"
#include <immintrin.h>
namespace ss {
constexpr int LD=56;
struct Frame {
    using Row=std::array<Mat,K>;
    Row f[K]{};
    void identity(){
        for(int i=0;i<K;i++)for(int j=0;j<K;j++)f[i][j]=(i==j?Mat(1)<<96:0);
    }
};
struct Product {
    // Decompose each fixed-point number into signed high and low digits
    // on 2^-45 and 2^-96. Ignore a mixed term with the high digit below
    // 2^13. Costs per product are bounded in notes/error.md.
    static constexpr i64 half=i64(1)<<50,offset=i64(1)<<51;
    static constexpr i64 threshold=i64(1)<<13;
    struct alignas(64) Yrow{
        i64 h[2][LD],l[2][LD];
        i64 from(const Frame::Row& r){
            i64 high=0,low=0;
            for(int j=0;j<K;j++){
                Mat x=r[j];CHECK(within(x,16));
                i64 a=i64((x+half)>>51),b=i64(u64(x)<<13)>>13;
                high|=std::abs(a); low|=std::abs(b);
                h[0][j]=offset+a;h[1][j]=offset-a;
                l[0][j]=offset+b;l[1][j]=offset-b;
            }
            return high;
        }
    };
    struct Arow{
        struct Unit {int k,j;i64 a;};
        Unit data[(M+1)*N];
        int size;
        i64 low[M+1][N];
        void init(const Jacobian& m,int i){
            size=0;
            for(int k=0;k<=me;k++)for(int j=0;j<N;j++){
                Mat x=m.A[k][i][j];CHECK(within(x,32));
                i64 a=i64((x+half)>>51);
                if(a)data[size++]={k,j,a};
                low[k][j]=i64(u64(x)<<13)>>13;
            }
        }
    };
    Arow A[N];
    Yrow Y[M+1][N];
    unsigned char mark[M+1][N];
    struct Unit {int k,j; i64 low_limit;};
    Unit heavy[(M+1)*N];int nh;
    void start(int n,int j,const Frame::Row& r){
        if(!n&&!j)nh=0;
        auto high=Y[n][j].from(r);
        mark[n][j]=high!=0;
        if(high>=threshold){
            // 2^(63 - bit_width(high)) <= 2^63/high.
            heavy[nh++]={n,j,i64(1)<<(__builtin_clzll(u64(high))-1)};
        }
    }
    void row(int n,int i,Frame::Row &z) const{
        const auto& rr=A[i];
        __m512i lo[7]{},hi[7]{},mid[7]{};
        i64 p=0,m=0;
        for(int l=0;l<rr.size;l++){
            auto [k,j,a]=rr.data[l];if(k>n)break;
            const auto &r=Y[n-k][j];
            i64 c=std::abs(a); const auto t=_mm512_set1_epi64(c);
            if(mark[n-k][j]){
            p+=c;
            auto *y=r.h[a<0];
            #pragma GCC unroll 7
            for(int e=0;e<7;e++){
                auto f=_mm512_load_si512(y+8*e);
                hi[e]=_mm512_madd52hi_epu64(hi[e],t,f);
                lo[e]=_mm512_madd52lo_epu64(lo[e],t,f);
            }
            }
            if(c>=threshold){
                m+=c;auto *f=r.l[a<0];
                #pragma GCC unroll 7
                for(int e=0;e<7;e++)mid[e]=_mm512_madd52hi_epu64(mid[e],t,_mm512_load_si512(f+8*e));
            }
        }
        for(int l=0;l<nh;l++){
            auto [k,j,limit]=heavy[l]; i64 b=rr.low[n-k][j];
            if(std::abs(b)>limit) {
                i64 c=std::abs(b);m+=c;
                auto *y=Y[k][j].h[b<0]; const auto t=_mm512_set1_epi64(c);
                #pragma GCC unroll 7
                for(int e=0;e<7;e++)mid[e]=_mm512_madd52hi_epu64(mid[e],t,_mm512_load_si512(y+8*e));
            }
        }
        alignas(64) u64 hs[LD],ms[LD],ls[LD];
        #pragma GCC unroll 7
        for(int e=0;e<7;e++){
            _mm512_store_si512(hs+e*8,hi[e]);_mm512_store_si512(ms+e*8,mid[e]);
            _mm512_store_si512(ls+e*8,lo[e]);
        }
        const i128 correction=(i128(p)<<51)+m;
        for(int j=0;j<K;j++){
            i128 t=(i128(hs[j])<<52)+ls[j]+i128(ms[j])*2-correction;
            z[j]=t*64;CHECK(within(z[j],2000000));
        }
    }
};
struct Tangent {
    using Row=Frame::Row;
    Row y[M+3][N];
    Product product;
    void build(const Nominal& p,const Jacobian& g,const Frame& F) {
        for(int i=0;i<N;i++){
            y[0][i]=F.f[i];for(int c=0;c<K;c++)y[1][i][c]=F.f[N+i][c]>>LOGH;
            product.A[i].init(g,i);
        }
        for(int n=0;n<=me;n++){
            for(int i=0;i<N;i++)product.start(n,i,y[n][i]);
            for(int i=0;i<N;i++){
                Row z;product.row(n,i,z);
                for(int j=0;j<K;j++){
                    Mat a=mul(z[j],narrow(p.invacc[n]))>>(2*LOGH);
                    CHECK(within(a,16));
                    CHECK(small(a*((n+1)*(n+2)*(1<<(2*LOGH)))-z[j],79));
                    y[n+2][i][j]=a;
                }
            }
        }
    }
    void advance(Frame& F)const {
        for(int i=0;i<N;i++)for(int j=0;j<K;j++){
            Mat q=y[0][i][j],v=0;
            for(int k=1;k<=me+2;k++){q+=y[k][i][j];v+=y[k][i][j]*(k*(1<<LOGH));}
            F.f[i][j]=q;F.f[N+i][j]=v;
        }
    }
};
}
