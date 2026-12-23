"""Add scalar x86-64 dispatch to the IFMA row transformation."""

SCALAR = r"""
    // The IFMA high and low halves of c*y sum to the full product with
    // the high half shifted by 52. Each mixed product uses only its high
    // half and doubles it. Remove the same signed-digit offsets at the end.
    void scalar_row(int n,int i,Frame::Row &z) const {
        const auto& rr=A[i];
        i128 full[K]{};
        i64 mixed[K]{},p=0,m=0;
        auto mix=[&](i64 c,const i64* f){
            m+=c;
            for(int j=0;j<K;j++)mixed[j]+=i64((i128(c)*f[j])>>52);
        };
        for(int l=0;l<rr.size;l++){
            auto [k,j,a]=rr.data[l]; if(k>n)break;
            const auto &r=Y[n-k][j];
            i64 c=std::abs(a);
            if(mark[n-k][j]){
                p+=c;
                const auto* y=r.h[a<0];
                for(int t=0;t<K;t++)full[t]+=i128(c)*y[t];
            }
            if(c>=threshold)mix(c,r.l[a<0]);
        }
        for(int l=0;l<nh;l++){
            auto [k,j]=heavy[l]; i64 b=rr.low[n-k][j];
            if(b)mix(std::abs(b),Y[k][j].h[b<0]);
        }
        const i128 correction=(i128(p)<<51)+m;
        for(int j=0;j<K;j++){
            i128 t=full[j]+2*i128(mixed[j])-correction;
            z[j]=t*64; CHECK(within(z[j],2000000));
        }
    }
    void row(int n,int i,Frame::Row &z) const {
        static const bool fast=__builtin_cpu_supports("avx512f")
            && __builtin_cpu_supports("avx512ifma") && !std::getenv("SS9_FORCE_SCALAR");
        if(fast)ifma_row(n,i,z);
        else scalar_row(n,i,z);
    }
    __attribute__((target("avx512f,avx512ifma"),noinline))
    void ifma_row(int n,int i,Frame::Row &z) const{
"""

def change(text,old,new):
    if text.count(old)!=1:
        raise ValueError("unexpected source: "+old)
    return text.replace(old,new)

def transform(text):
    text=change(text,"#include <immintrin.h>","#include <immintrin.h>\n#include <cstdlib>")
    return change(text,"    void row(int n,int i,Frame::Row &z) const{\n",SCALAR)
