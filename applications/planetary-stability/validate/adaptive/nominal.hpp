#pragma once
#include "sparse.hpp"
#include <array>
#include <cstring>
// The approximate acceleration of one edge is d*W. The scalar identities
// S=d.d, 2 S W' + 3 S' W=0, W(0)=kappa / |d(0)|^3 give tests for this edge.
// No untested assumption on an omitted Taylor coefficient of the true orbit.
namespace ss {
struct Path {
    using Position=std::array<Real,N>;
    Position q{},v{};
    Path() {std::copy_n(initial_q,N,q.begin());std::copy_n(initial_v,N,v.begin());}
};
struct Nominal {
    using Position=Path::Position;
    struct Orb {
        Real d[3][P+1],s[P+1],w[P+1],is;
        Digits dd[3],ss,sw,ww;
    };
    Position x[P+3];
    Orb edges[EDGES];
    Real invacc[P+1],inv2[P+1];
    static constexpr int limit=P;
    Nominal(){
        for(int n=0;n<=P;n++){
            invacc[n]=invint((n+1)*(n+2));inv2[n]=invint(n?2*n:1);
        }
    }
    void radial(Orb& a){
        Real s=a.s[0];CHECK(whole(1)<times(s,32) && s<whole(8192));
        Real z=from_d(1./std::sqrt(to_d(s)));
        for(int k=0;k<3;k++){
            CHECK(positive(z)&&z<whole(6));
            z=mul(z,whole(3)-mul(s,mul(z,z)))>>1;
        }
        CHECK(positive(z)&&z<whole(6));
        a.is=mul(z,z);
        CHECK(small(mul(s,a.is)-whole(1),142));
        a.w[0]=mul(kappa[0],mul(z,a.is));
        CHECK(positive(a.w[0])&&a.w[0]<whole(8));
    }
    // Degree n of a product. Later digits may be omitted only if the
    // resulting absolute error is charged in the arithmetic proof.
    static inline Real dot(const Real *a,const Real *b,int n){
        Real c{};
        for(int k=0;k<=n;k++) c+=mul(a[k],b[n-k]);
        return c;
    }
    void build(const Path& prev){
        pe=P; me=M;
        x[0]=prev.q;
        for(int i=0;i<N;i++){
            CHECK(within(x[0][i],64)&&within(prev.v[i],1));
            x[1][i]=prev.v[i]>>LOGH;
        }
        for(int n=0;n<=P;n++){
            Position acc{};
            Real sun[3]{};
            for(int l=0;l<EDGES;l++){
                auto [i,j]=edge(l);
                Orb& a=edges[l];
                Real s{};
                for(int c=0;c<3;c++){
                    auto* d=a.d[c];
                    d[n]=j==BODIES?x[n][3*i+c]:x[n][3*i+c]-x[n][3*j+c];
                    a.dd[c].put(n,d[n]);
                    s+=prod<true>(a.dd[c],a.dd[c],n);
                }
                CHECK(within(s,8192));
                a.s[n]=s;
                if(!n){radial(a);a.ss.put(0,{});a.sw.put(0,{});}
                else {
                    CHECK(within(s,16));
                    a.ss.put(n,s); a.sw.put(n,times(s,n));
                    Real b=times(prod(a.ss,a.ww,n,1),2*n)+prod(a.sw,a.ww,n,1);
                    CHECK(within(b,20000000));
                    a.w[n]=-mul(mul(b,inv2[n]),a.is);
                    CHECK(within(a.w[n],8));
                    CHECK(small(times(mul(a.s[0],a.w[n]),2*n)+b,136));
                }
                a.ww.put(n,a.w[n]);
                for(int c=0;c<3;c++){
                    Real g=prod(a.dd[c],a.ww,n);
                    if(j==BODIES){acc[3*i+c]-=g;sun[c]+=mul(mass_fraction[i],g);}
                    else {acc[3*i+c]-=mul(mass_fraction[j],g);
                          acc[3*j+c]+=mul(mass_fraction[i],g);}
                }
            }
            for(int i=0;i<N;i++){
                Real a=acc[i]-sun[i%3];
                Real z=mul(a,invacc[n])>>(2*LOGH);
                CHECK(within(z,1));
                CHECK(small(times(z,(n+1)*(n+2)*(1<<(2*LOGH)))-a,140));
                x[n+2][i]=z;
            }
            // Only a heuristic. Rejecting a shortened trial leaves y unchanged.
            if(shorten && n>=32 && n<P && (n%2==0)){
                bool ready=true;
                for(int l=0;l<EDGES;l++){
                    auto &o=edges[l];
                    if(!small(o.w[n],SELECTOR) || !small(o.s[n],SELECTOR-2)){
                        ready=false; break;
                    }
                }
                if(ready){
                    pe=n;
                    me=std::clamp((n*53+99)/100+GUARD_M,17,M);
                    break;
                }
            }
        }
    }
    void advance(Path& state) const{
        for(int i=0;i<N;i++) {
            Real q=x[0][i],v{};
            for(int n=1;n<=pe+2;n++) {q+=x[n][i];v+=times(x[n][i],n*(1<<LOGH));}
            state.q[i]=q;state.v[i]=v;
        }
    }
};
}
