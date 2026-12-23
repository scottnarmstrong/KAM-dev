#pragma once
#include "nominal.hpp"
namespace ss {
// Scalar 96-bit power-series arithmetic for tidal matrices. Signed digits
// on 2^-48 and 2^-96. Omit only the product of the two lower digits.
struct Small {
    i64 a[M+1],b[M+1];
    int last;
    void put(int k,Mat x){
        if(!k)last=-1;
        CHECK(within(x,32768));
        a[k]=i64((x+(i128(1)<<47))>>48);
        b[k]=i64(u64(x)<<16)>>16;
        if(a[k])last=k;
    }
};
inline Mat inner(const Small& a,const Small& b,int n,int first=0){
    int u=std::min(n,a.last),w=std::max(n-b.last,first);
    i128 z=dp(a.a,b.a+n,w,u);
    i128 y=dp(a.a,b.b+n,first,u)+dp(a.b,b.a+n,w,n);
    return z+(y>>48);
}
struct Jacobian {
    Mat A[M+1][N][N];
    // Tidal matrix for one edge, W I - 3 d (W d / S)^t.
    struct E {
        Mat R[M+1],H[3][M+1],J[6][M+1];
    };
    E jac[EDGES];
    void build(const Nominal& path) {
        std::memset(A,0,sizeof A);
        for(int l=0;l<EDGES;l++){
            auto [i,j]=edge(l);
            const auto &v=path.edges[l]; auto &p=jac[l];
            Small d[3],s,r,hd[3];
            const Mat inv=narrow(v.is);
            const Mat mi=narrow(mass_fraction[i]);
            const Mat mj=j==BODIES?0:narrow(mass_fraction[j]);
            for(int n=0;n<=me;n++){
                for(int c=0;c<3;c++)d[c].put(n,narrow(v.d[c][n]));
                s.put(n,narrow(v.s[n]));
                Mat w=narrow(v.w[n]);
                Mat b=w-(n?inner(s,r,n,1):0);
                p.R[n]=mul(b,inv);
                CHECK(within(p.R[n],512));
                CHECK(small(mul(narrow(v.s[0]),p.R[n])-b,80));
                r.put(n,p.R[n]);
                for(int c=0;c<3;c++){
                    p.H[c][n]=inner(r,d[c],n);
                    CHECK(within(p.H[c][n],256));
                    hd[c].put(n,p.H[c][n]);
                }
                int ij=0;
                for(int a=0;a<3;a++)for(int b=a;b<3;b++){
                    Mat z=(a==b?w:0)-3*inner(hd[a],d[b],n);
                    CHECK(within(z,64));p.J[ij++][n]=z;
                    Mat zi=mul(mi,z),zj=mul(mj,z);
                    auto add=[&](int a0,int b0) {
                        if(j==BODIES){
                            A[n][3*i+a0][3*i+b0]-=z;
                            for(int k=0;k<BODIES;k++)A[n][3*k+a0][3*i+b0]-=zi;
                        }else{
                            A[n][3*i+a0][3*i+b0]-=zj;
                            A[n][3*i+a0][3*j+b0]+=zj;
                            A[n][3*j+a0][3*i+b0]+=zi;
                            A[n][3*j+a0][3*j+b0]-=zi;
                        }
                    };
                    add(a,b);if(a!=b)add(b,a);
                }
            }
        }
    }
};
}
