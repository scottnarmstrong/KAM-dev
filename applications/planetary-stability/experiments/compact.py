"""Generate a separate version with a shorter trial and an unmodified fallback.

An error in the degree predictor can only cost time. Adaptive steps must pass
the same bounds, with increased reported tails accounting for the difference
in the lowest possible omitted degrees.
"""
from pathlib import Path
import hashlib,sys
BASE=Path(__file__).resolve().parents[1]
improved='--prune' in sys.argv
OUT=BASE/('build/prune' if improved else 'build/compact')
INPUT=BASE/'validate'
OUT.mkdir(exist_ok=True,parents=True)

def once(s,a,b):
    if s.count(a)!=1:raise ValueError((a,s.count(a)))
    return s.replace(a,b)
def read(f):
    text=(INPUT/f).read_text()
    # Restore the historical header terminator for a byte comparison.
    return text+'\n' if f=='fixed.hpp' else text
def save(f,s):
    t=OUT/f
    if not t.exists() or t.read_text()!=s:t.write_text(s)
for f in ['sparse.hpp','vertices.hpp','initial.h']:
    save(f,read(f))
save('fixed.hpp',read('fixed.hpp')+'''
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
''')
s=read('nominal.hpp')
s=once(s,'        x[0]=prev.q;', '''        pe=P; me=M;
        x[0]=prev.q;''')
s=once(s,'                x[n+2][i]=z;\n            }','''                x[n+2][i]=z;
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
            }''')
s=once(s,'n<=P+2','n<=pe+2')
save('nominal.hpp',s)
s=once(read('jac.hpp'),'n<=M','n<=me')
save('jac.hpp',s)
s=read('transport.hpp')
s=s.replace('k<=M','k<=me').replace('n<=M','n<=me')
if improved:
    # One low scalar b at scale 2^-96 times a high digit in a row Y at
    # scale 2^-45 can be omitted if |b| max |Y| < 2^63. This uses exactly
    # the old 2^-78 allowance. The row OR bounds every absolute digit.
    s=once(s,'struct Unit {int k,j;};','struct Unit {int k,j; i64 low_limit;};')
    s=once(s,'if(high>=threshold)heavy[nh++]={n,j};',
        '''if(high>=threshold){
            // 2^(63 - bit_width(high)) <= 2^63/high.
            heavy[nh++]={n,j,i64(1)<<(__builtin_clzll(u64(high))-1)};
        }''')
    s=once(s,'auto [k,j]=heavy[l];','auto [k,j,limit]=heavy[l];')
    s=once(s,'if(b) {','if(std::abs(b)>limit) {')
save('transport.hpp',s)

s=read('tails.hpp')
s=s.replace('k<=P','k<=pe').replace('k=P+1','k=pe+1').replace('k<=M','k<=me')
s=s.replace('n<=M','n<=me').replace('if(n>M)','if(n>me)')
s=s.replace(',P))',',pe))').replace(',M))',',me))')
# dd, ss, ww, rr, hh, yn, an are zero-initialized. dx, sx are assigned
# through the maximum degrees, including the +1 allowances.
s=once(s,'    bool add(const Nominal& path','    bool compute(const Nominal& path')
s=once(s,'    void display()const{\n        for(auto& c:r)', '''    bool add(const Nominal& path,const Jacobian& a,const Tangent& t) {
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
        for(auto& c:r)''')
save('tails.hpp',s)
s=read('driver.cpp')
s=once(s,'bool step(Trial& a,int e) {','''u64 fallbacks=0,attempts=0,npe=0,nme=0;
bool step(Trial& a,int e) {
    attempts++;
    shorten=true;''')
s=once(s,'    if(!next.add(orbit,gradient,tangent)){','''    bool ok=next.add(orbit,gradient,tangent);
    if(!ok && pe<P){
        fallbacks++;
        shorten=false;
        orbit.build(y.state);gradient.build(orbit);tangent.build(orbit,gradient,y.frame);
        next=a.bounds;
        ok=next.add(orbit,gradient,tangent);
    }
    if(!ok){''')
s=once(s,'    a.bounds=next;', '''    npe+=pe;nme+=me;
    a.bounds=next;''')
s=once(s,'    std::printf("END ','''    std::fprintf(stderr,"ADAPT %llu retries in %llu attempts | P %.3f M %.3f\\n",
       (unsigned long long)fallbacks,(unsigned long long)attempts,double(npe)/(duration*STEPS),double(nme)/(duration*STEPS));
    std::printf("END ''')
s=once(s,'SS9 1 %d','SS9A 1 %d')
save('driver.cpp',s)
s=once(read('dump.cpp'),'    std::printf("JET ','''    std::fprintf(stderr,"EFFECTIVE %d %d\\n",pe,me);
    for(int k=pe+3;k<=P+2;k++)orbit.x[k]={};
    for(auto &d:orbit.edges)for(int k=pe+1;k<=P;k++){d.s[k]={};d.w[k]={};}
    for(int k=me+3;k<=M+2;k++)for(auto& x:tangent.y[k])x={};
    for(int k=me+1;k<=M;k++){
        for(auto& r:gradient.jac){
            r.R[k]=0;for(auto& z:r.H)z[k]=0;for(auto& z:r.J)z[k]=0;
        }
        for(auto& r:gradient.A[k])for(auto& z:r)z=0;
    }
    std::printf("JET ''')
save('dump.cpp',s)
def hash_(p):return hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(BASE))+'\n'
save('sources.sha256',''.join(hash_(p) for p in [Path(__file__).resolve()]+
    [INPUT/(p.name) for p in sorted(OUT.iterdir()) if p.suffix in ('.h','.cpp','.hpp') and (INPUT/p.name).exists()]))
