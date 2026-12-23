#pragma once
#include "tails.hpp"
#include <cinttypes>
namespace ss {
constexpr int elements_n=27;
// Compute the inverse in double as advice. Integer operations at every
// vertex check the left residual and both norm bounds.
struct Nodes {
    u64 B=0,C=0,E=0;
    i64 mn[elements_n],mx[elements_n];
    Nodes(){for(int i=0;i<elements_n;i++){mn[i]=INT64_MAX;mx[i]=INT64_MIN;}}
    void frame(const Frame &f){
        alignas(64) double y[K][2*LD];
        alignas(64) i64 z[K][LD];
        for(int i=0;i<K;i++){
            Mat n=0;
            for(int j=0;j<K;j++){
                Mat a=f.f[i][j];CHECK(within(a,16));
                n+=ab(a);z[i][j]=i64(a>>39);
                y[i][j]=to_d(a);y[i][LD+j]=i==j?1.:0.;
            }
            CHECK(n<=64*U);B=std::max(B,u64(n>>48));
            for(int j=K;j<LD;j++){y[i][j]=0;y[i][LD+j]=0;}
        }
        // Partial pivoting. All divisions are checked afterwards by P F.
        for(int i=0;i<K;i++){
            int p=i;
            for(int j=i+1;j<K;j++)if(std::abs(y[j][i])>std::abs(y[p][i]))p=j;
            if(p!=i)for(int j=0;j<2*LD;j++)std::swap(y[i][j],y[p][j]);
            const double b=y[i][i];CHECK(std::isfinite(b)&&std::abs(b)>1.e-14);
            const double inv=1/b;
            int k0=i&~7;
            for(int j=k0;j<2*LD;j++)y[i][j]*=inv;
            for(int j=0;j<K;j++)if(j!=i){
                const double c=y[j][i];
                for(int l=k0;l<2*LD;l++)y[j][l]-=c*y[i][l];
            }
        }
        for(int i=0;i<K;i++){
            i64 p[K];u64 total=0;
            for(int j=0;j<K;j++){
                double a=y[i][j+LD];CHECK(std::isfinite(a)&&std::abs(a)<0x1p32);
                p[j]=i64(a*0x1p29);
                total+=u64(std::abs(p[j]));CHECK(total<=(u64(1)<<61));
            }
            C=std::max(C,total);
            i128 row[K]{},e=0;
            row[i]=i128(1)<<86;
            for(int k=0;k<K;k++)for(int j=0;j<K;j++)row[j]-=i128(p[k])*z[k][j];
            for(int j=0;j<K;j++)e+=ab(row[j]);
            CHECK(e<=(i128(1)<<80));
            E=std::max(E,u64(e>>38));
        }
    }
    void note(int i,Mat a){
        CHECK(within(a,16));
        i64 v=i64(a>>48);
        mn[i]=std::min(mn[i],v);mx[i]=std::max(mx[i],v);
    }
    // Approximate 1/a, e^2 and sin^2(inclination) on the 2^-96 grid.
    // The true vertex error is bounded separately. Require positive h_z.
    void elements(const Path& s){
        for(int j=0;j<BODIES;j++){
            Mat x[3],v[3],d=0,w=0,l=0,lz=0;
            for(int a=0;a<3;a++){
                x[a]=narrow(s.q[3*j+a]);v[a]=narrow(s.v[3*j+a]);
                CHECK(within(x[a],64)&&within(v[a],1));
                d+=mul(x[a],x[a]);w+=mul(v[a],v[a]);
                for(int b=0;b<a;b++){
                    Mat h=mul(x[b],v[a])-mul(x[a],v[b]);
                    CHECK(within(h,4));l+=mul(h,h);
                    if(a==1){CHECK(h>0);lz=mul(h,h);}
                }
            }
            Mat g=mul(narrow(kappa[0]),U+narrow(mass_fraction[j]));
            CHECK(d>U/16&&d<4096*U&&g>U/27&&g<U/25&&l>U/128&&l<4*U);
            Mat r=narrow(from_d(1./std::sqrt(to_d(d))));
            Mat z=narrow(from_d(1./to_d(g))),il=narrow(from_d(1./to_d(l)));
            CHECK(r>0&&r<4*U&&z>0&&z<28*U&&il>0&&il<128*U);
            r=mul(r,3*U-mul(d,mul(r,r)))>>1;
            z=mul(z,2*U-mul(g,z));
            il=mul(il,2*U-mul(l,il));
            CHECK(r>0&&r<4*U&&z>0&&z<28*U&&il>0&&il<128*U);
            CHECK(small(mul(d,mul(r,r))-U,74)&&small(mul(g,z)-U,74)&&small(mul(l,il)-U,74));
            Mat alpha=2*r-mul(w,z);
            Mat e2=U-mul(l,mul(alpha,z));
            Mat isq=U-mul(lz,il);
            CHECK(alpha>0&&alpha<4*U&&within(e2,1)&&within(isq,1));
            note(3*j,alpha);note(3*j+1,e2);note(3*j+2,isq);
        }
    }
    void add(const Path& s,const Frame& f){frame(f);elements(s);}
    void display()const {
        std::printf("F %.6f inverse %.5g defect %.2g\n",B*0x1p-48,C*0x1p-29,E*0x1p-48);
    }
};
}
