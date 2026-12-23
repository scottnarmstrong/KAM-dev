"""Generate the two-thread ten-body solver from an unchanged SS9A source set."""
from pathlib import Path
import subprocess,hashlib,argparse
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
FOLDER=ROOT/'build/prune'

def sub(s,needle,value):
    if s.count(needle)!=1:raise ValueError(needle)
    return s.replace(needle,value)

def generate(dst,sanitize=False):
    dst.mkdir(parents=True,exist_ok=False)
    files=[Path(__file__).resolve(),HERE/'prefetch.hpp',FOLDER/'sources.sha256']
    subprocess.run(['sha256sum','-c','--quiet',str(files[-1])],cwd=ROOT,check=True)
    (dst/'prefetch.hpp').write_bytes(files[1].read_bytes())
    for name in ['vertices.hpp','tails.hpp','transport.hpp','jac.hpp','nominal.hpp','sparse.hpp','fixed.hpp','initial.h']:
        f=FOLDER/name;files.append(f)
        data=f.read_text()
        if name=='fixed.hpp':
            for field in ('static u64 current_step','inline int LOGH','inline int pe','inline bool shorten'):
                data=sub(data,field,field.replace(' ',' thread_local ',1))
        (dst/name).write_text(data)
    f=FOLDER/'driver.cpp';files.append(f)
    src=f.read_text()
    src=sub(src,'using namespace ss;','#include "prefetch.hpp"\nusing namespace ss;')
    src=sub(src,'Nominal orbit;\nJacobian gradient;','Lookahead future;\nu64 last_tick=0;')
    old='    orbit.build(y.state);gradient.build(orbit);tangent.build(orbit,gradient,y.frame);'
    src=sub(src,'    CHECK(e==2||e==3);LOGH=e;\n'+old,
          '''    CHECK(e==2||e==3);LOGH=e;
    Nominal& orbit=future.current().orbit;
    Jacobian& gradient=future.current().gradient;
    future.prepare(e,y.state);
    if(e==2)future.submit(last_tick);
    tangent.build(orbit,gradient,y.frame);''')
    src=sub(src,'auto t=std::clock();','last_tick=finish;future.start();\n    auto t=std::chrono::steady_clock::now();')
    src=sub(src,'            ++current_step;','            ++current_step;\n            future.collect(y.state);')
    src=sub(src,'auto sec=(std::clock()-t)/double(CLOCKS_PER_SEC);',
                'auto sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();')
    src=sub(src,'    std::fprintf(stderr,"ADAPT','    future.finish();\n    std::fprintf(stderr,"ADAPT')
    (dst/'driver.cpp').write_text(src)
    flags=['-march=native','-std=c++20','-Wall','-Wextra','-fno-math-errno','-mprefer-vector-width=512',
        '-DSTATE_DEG=66','-DFRAME_DEG=36','-DKEEP_ANNUAL','-pthread']
    if not sanitize:flags+=['-O3','-fwrapv']
    else:flags+=['-g','-O1','-fsanitize=undefined','-fno-sanitize-recover=all']
    cmd=['g++',*flags,str(dst/'driver.cpp'),'-o',str(dst/'run')]
    (dst/'command.txt').write_text(' '.join(cmd)+'\n')
    subprocess.run(cmd,cwd=ROOT,check=True)
    files+=list(dst.iterdir())
    (dst/'manifest.sha256').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+
        str(f.resolve().relative_to(ROOT))+'\n' for f in sorted(files)))

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--out',type=Path,default=Path('build/dual'))
    a.add_argument('--sanitize',action='store_true')
    args=a.parse_args()
    generate(args.out.resolve(),args.sanitize)
