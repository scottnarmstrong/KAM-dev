"""Replay complete years of a pinned K47 run, checking every output byte.

The annual checkpoint layout makes each year reproducible in isolation.
The default checks the first and last year. Use --all for the whole archive.
"""
from report import *
from audit_jets import build
from configure import generate
import tempfile, subprocess as sp

def replay(folder,frame,selected=None,all_years=False,sanitize=False):
    rec=read(folder/'run.log')
    yrs=rec[-1]['stop']
    check(all(z['stop']==z['start']+1 for z in rec),'need annual reports')
    first=rec[0]['start']
    if first==0:check(initial(frame)==checkpoint(folder,0),'initial condition')
    for y in range(first,yrs+1):checkpoint(folder,y)
    annual=compare_annual(folder,first,yrs)
    step=(K+1)*8
    choose=list(range(first,yrs)) if all_years else sorted(set(selected if selected else [first,yrs-1]))
    check(choose and min(choose)>=first and max(choose)<yrs,'replay dates')
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        generate(tmp)
        build(tmp/'driver.cpp',tmp/'run-k47',sanitize,'-O3' if not sanitize else '-O2')
        for y in choose:
            with (tmp/'run.log').open('wb') as log:
                sp.run([tmp/'run-k47',frame,'1','1','1',tmp,folder/f't{y}.bin'],stdout=log,check=True)
            check(checkpoint(folder,y)==checkpoint(tmp,y),'start')
            check(checkpoint(folder,y+1)==checkpoint(tmp,y+1),'endpoint')
            check(read(tmp/'run.log')==[rec[y-first]],'archived extrema and crossing counts')
            check(annual[(y-first)*step:(y+2-first)*step]==(tmp/'annual.bin').read_bytes(),'annual')
    print(f'Replayed {len(choose)} complete years including variations, endpoints and observables.')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('folder',type=Path)
    p.add_argument('frame',type=Path)
    p.add_argument('--years',nargs='+',type=int)
    p.add_argument('--all',action='store_true')
    p.add_argument('--sanitize',action='store_true')
    a=p.parse_args()
    replay(a.folder,a.frame,a.years,a.all,a.sanitize)
