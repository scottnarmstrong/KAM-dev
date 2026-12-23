"""Build the untrusted fixed and adaptive generators in private directories."""
from pathlib import Path
import hashlib,sys,subprocess
from generate import HERE,OUT,FORMAL
sys.path.insert(0,str(FORMAL/'native'))
from portable import transform,change

PROJECT=FORMAL.parent
INCLUDES=('driver.cpp','sparse.hpp','fixed.hpp','initial.h','nominal.hpp',
          'jac.hpp','transport.hpp','tails.hpp','vertices.hpp')
SOURCES=[Path(__file__),FORMAL/'native/portable.py',FORMAL/'native/emit.cpp',FORMAL/'native/propose.rs']
CXX=['g++','-std=c++20','-O3','-march=x86-64','-mtune=generic','-ffp-contract=off',
     '-Wall','-Wextra','-Wno-unused-function','-fno-math-errno','-fwrapv',
     '-mprefer-vector-width=512','-DSTATE_DEG=66','-DFRAME_DEG=36']

def make(adaptive):
    src=PROJECT/'validate'
    folder=OUT/('adaptive' if adaptive else 'fixed')
    folder.mkdir(exist_ok=True,parents=True)
    for name in INCLUDES:
        origin = src/'adaptive'/name if adaptive and (src/'adaptive'/name).is_file() else src/name
        text=origin.read_text()
        # Preserve the final empty line in the original generator inventory.
        if name=='fixed.hpp' and not adaptive:
            text=text.rstrip()+'\n\n'
        SOURCES.append(origin)
        if name=='transport.hpp':
            text=transform(text)
            if adaptive:
                text=change(text,'auto [k,j]=heavy[l]; i64 b=rr.low[n-k][j];',
                                  'auto [k,j,limit]=heavy[l]; i64 b=rr.low[n-k][j];')
                text=change(text,'if(b)mix(std::abs(b),Y[k][j].h[b<0]);',
                                  'if(std::abs(b)>limit)mix(std::abs(b),Y[k][j].h[b<0]);')
        dst=folder/name
        dst.write_text(text)
        SOURCES.append(dst)
    text=change((FORMAL/'native/emit.cpp').read_text(),'../../validate/driver.cpp','driver.cpp')
    if adaptive:
        # Clear old coefficients of an earlier, longer step. The integrator
        # only reads its chosen degrees. The Lean reader always gets 66/36.
        text=change(text,'void piece(int e){','''void piece(int e){
    CHECK(32<=pe && pe<=P && 17<=me && me<=M);
    for(int k=pe+3;k<=P+2;k++)orbit.x[k]={};
    for(auto &d:orbit.edges)for(int k=pe+1;k<=P;k++)d.w[k]={};
    for(int k=me+3;k<=M+2;k++)for(auto& x:tangent.y[k])x={};
    for(auto &r:gradient.jac)for(auto &z:r.J)for(int k=me+1;k<=M;k++)z[k]=0;''')
    (folder/'emit.cpp').write_text(text)
    subprocess.run(CXX+['emit.cpp','-o','emit'],cwd=folder,check=True)
    SOURCES.extend([folder/'emit.cpp',folder/'emit'])

def run():
    make(False)
    make(True)
    text=change((FORMAL/'native/propose.rs').read_text(),'(1u64<<29) as f64','(1u64<<30) as f64')
    # Tighten the optional shortening heuristic for the later residual tests.
    text=change(text,'if jets { 1 << 23 } else { 1 << 16 }',
                     'if jets { 1 << 20 } else { 1 << 13 }')
    (OUT/'propose.rs').write_text(text)
    subprocess.run(['rustc','--edition','2021','-C','opt-level=3','-C','target-cpu=x86-64',
                    '-C','overflow-checks=yes','propose.rs','-o','propose'],cwd=OUT,check=True)
    SOURCES.extend([OUT/'propose.rs',OUT/'propose'])
    with (OUT/'producer.sha256').open('w') as f:
        for p in sorted(set(SOURCES)):
            print(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(PROJECT)),file=f)

if __name__=='__main__':run()
