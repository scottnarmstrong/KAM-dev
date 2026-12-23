"""Read a contiguous chain of SS9 and adaptive SS9A integrations.

An adaptive log is never passed to the fixed-degree command. The new reader
checks the common upper envelopes. The factor of two for shortened tails
is included by the adaptive integrator before reduction to block maxima.
All starting dates and states are checked against the actual preceding file.
"""
import json,sys,hashlib,math,re
from fractions import Fraction as R
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'validate'),str(ROOT/'src')]
from report import (check,sha,initial,checkpoint,manifest,elements,rows,norm_bounds,
                    to_float,up,down,read as fixed_read)
from majorants import K,M,P,U,V,EB,DB,prove,compare,b
from rebase import transition,STATE,proposal
from annual import records,REC
from propagate import weights
from stitch import integrated_weights,segments,verify as plain_verify
from correlated import transitions,simulate,verify
from sharp import allowance
from integrated import bounds
from guards import vertex,ranges
from model import NAMES
FRAME=ROOT/'inputs/frame.txt'
LONG=ROOT/'inputs/b1000000.txt'
MODEL=ROOT/'inputs/model.json'
EXECUTABLE={'SS9':ROOT/'run-main','SS9A':ROOT/'build/prune/run'}
DUAL=ROOT/'build/dual/run'
HEADERS=['driver.cpp','sparse.hpp','fixed.hpp','initial.h','nominal.hpp',
         'jac.hpp','transport.hpp','tails.hpp','vertices.hpp']
CAPS=([-132,-128,-128,-69,-69,-77,-69]*2+
      [-132,-119,-119,-60,-60,-68,-60]*2+[-65,3,6])
def rel(p):
    return str(Path(p).resolve().relative_to(ROOT))

def read(folder,prefix=False):
    """Read either complete logs or explicitly frozen full blocks."""
    raw=(folder/'run.log').read_bytes()
    check(raw.endswith(b'\n'),'truncated end of log')
    lines=raw.decode('ascii').splitlines()
    check(len(lines)>1,'empty trajectory')
    tag=lines[0].split()[0]
    check(tag in EXECUTABLE,'unsupported integration')
    version,freq,p,m,start,target=rows(lines,0,tag,6)
    check((version,freq,p,m)==(1,128,66,36) and (P,M,K)==(66,36,54),'scales')
    check(0<=start<target<=128*10**7 and start%128==target%128==0,'years')
    complete=lines[-1]==f'END {target}'
    check(complete or prefix,'incomplete log')
    n=len(lines)-1-int(complete)
    check(n>0 and n%4==0,'incomplete block')
    prev=start
    blocks=[]
    for j in range(1,n+1,4):
        l,r,count,half,B,C,e=rows(lines,j,'BLOCK',7)
        check(l==prev and l<r<=target and r%128==0,'time mesh')
        check(0<=half<=count and 2*count-half==2*(r-l),'step count')
        B,C,d=norm_bounds(B,C,e)
        sq=rows(lines,j+1,'SQUARE',90)
        node=rows(lines,j+2,'NODES',54)
        tail=rows(lines,j+3,'TAIL',31)
        for k,(lo,hi) in enumerate(zip(sq[::2],sq[1::2])):
            check((759 if k<9 else 159)*(1<<48)<lo*10000
                  and lo<=hi<1<<63,'squared distance guards')
        check(all(-(16<<48)<=a<=v<16<<48 for a,v in zip(node[::2],node[1::2])),'element guards')
        check(all(-500<=v<=c for v,c in zip(tail,CAPS,strict=True)),'tail guards')
        blocks.append(dict(start=l,end=r,steps=count,half=half,B=B,C=C,d=d,sq=sq,node=node,tail=tail))
        prev=r
    check(not complete or prev==target,'terminal time')
    meta=dict(path=folder.name,start=start//128,through=prev//128,target=target//128,
              complete=complete,digest=hashlib.sha256(raw).hexdigest())
    return blocks,dict(**meta,scheme=tag)

def dependencies(tag):
    root=ROOT/('validate' if tag=='SS9' else 'build/prune')
    files=[EXECUTABLE[tag],FRAME,MODEL]+[root/f for f in HEADERS]
    if tag=='SS9A':
        listing=root/'sources.sha256'
        files+=[listing]
        found=check_manifest(listing)
        check({ROOT/'experiments/compact.py',*(ROOT/'validate'/f for f in HEADERS)}<=found,
              'incomplete sources of adaptive build')
        files.extend(sorted(found))
    return files

def check_manifest(path):
    found=set()
    for line in path.read_text().splitlines():
        h,s=line.split('  ',1)
        p=ROOT/s
        check(rel(p)==s and p not in found and h==sha(p),'source digest '+s)
        found.add(p)
    check(found,'empty source manifest')
    return found

def parallel_dependencies():
    root=DUAL.parent
    src=EXECUTABLE['SS9A'].parent
    manifest=root/'manifest.sha256'
    files=check_manifest(manifest)
    needed={DUAL,root/'command.txt',root/'prefetch.hpp',src/'sources.sha256',
            ROOT/'continuation/dual/build.py',ROOT/'continuation/dual/prefetch.hpp'}
    needed.update(folder/f for f in HEADERS for folder in (root,src))
    check(needed<=files,'adaptive two-thread generator or source missing')
    return [manifest,*sorted(files)]

def engine_check(job,log,source,ticks):
    engine=job['engine']
    check(engine in ('serial','dual'),'unknown adaptive solver')
    messages=[line for line in log.splitlines() if line.startswith('DUAL')]
    if engine=='serial':
        check(not messages,'unexpected dual diagnostic')
        return EXECUTABLE['SS9A']
    check(len(messages)==1,'dual diagnostic missing or duplicated')
    m=re.fullmatch(r'DUAL (\d+) prepared (\d+) used (\d+) discarded',messages[0])
    check(m is not None,'dual diagnostic format')
    prepared,used,discarded=map(int,m.groups())
    check(prepared==ticks-1==used+discarded,'dual prediction counts')
    check(set(parallel_dependencies())<=source,'parallel build manifest')
    return DUAL

def provenance(path,blocks,meta,first):
    """Strong checks for the archived integrations from the project root."""
    check(meta['complete'] and (path/'exit').read_text()=='0\n','unsuccessful process')
    source=check_manifest(path/'source.sha256')
    tag=meta['scheme']
    check(set(dependencies(tag))<=source,'missing input, executable or source')
    a=meta['start'];c=meta['through']
    check((tag=='SS9')==first and (first or a>0),'wrong order of builds')
    check(all(r['end']-r['start']==25*128 for r in blocks),'production block width')
    saved={int(f.stem[1:]) for f in path.glob('t*.bin') if f.stem[1:].isdigit()}
    check((c-a)%250==0 and saved==set(range(a,c+1,250)),'production checkpoints')
    log=(path/'timing.log').read_text()
    check('CHECK FAILED' not in log and 'Exit status: 0' in log,'process timing')
    files=[path/f for f in ('timing.log','source.sha256','exit')]
    if tag=='SS9A':
        invocation=path/'invocation.json'
        files.append(invocation)
        job=json.loads(invocation.read_text())
        check(job['scheme']==tag and job['through']==c,'scheme or terminal year')
        check({ROOT/'continuation/extend.py',ROOT/'continuation/chain.py'}<=source,'runner and reader')
        exe=engine_check(job,log,source,128*(c-a))
        start=ROOT/job['start']
        check(start in source and start.read_bytes()==checkpoint(path,a),'starting checkpoint')
        check(job['arguments']==[rel(exe),rel(FRAME),str(c-a),'25','250',
                                 rel(path),rel(start)],'recorded invocation')
        check('Command being timed: "chrt -i 0 nice -n 19 '+' '.join(job['arguments'])+'"' in log,
              'command mismatch')
        stats=re.findall(r'^ADAPT (\d+) retries in (\d+) attempts \| P ([0-9.]+) M ([0-9.]+)$',log,re.M)
        check(len(stats)==1,'adaptive diagnostics')
        retry,attempt,ps,ms=stats[0]
        check(int(retry)<=int(attempt)==sum(q['steps']+q['half']//2 for q in blocks),
              'attempt count')
        # A subdivided tick contributes two accepted degrees to the totals.
        check(32<=R(ps)<=132 and 17<=R(ms)<=72,'degree statistics')
        if 'basis' in job:
            basis=ROOT/job['basis']
            old=ROOT/job['original']
            join=path/'join/join.json'
            check({old,basis,join,ROOT/'validate/rebase.py'}<=source,'change of basis inputs')
            new,change=proposal(old.read_bytes(),basis)
            check(new==checkpoint(path,a) and json.loads(join.read_text())==
                  json.loads(json.dumps(change,default=str)),'column change replay')
    return list(source)+files

def prepare(paths,method='mean',prefix=False,production=False):
    check(paths and json.loads(MODEL.read_text())==manifest(),'exact model')
    check(not (production and prefix),'production requires complete logs')
    # Compare like paths with the absolute entries from check_manifest, including join.json.
    paths=[p.resolve() for p in paths]
    data=initial(FRAME)
    prev=0
    groups=[];raw=[]
    for i,folder in enumerate(paths):
        rr,r=read(folder,prefix)
        check(r['start']==prev and prev<r['through'],'noncontiguous spans')
        begin=checkpoint(folder,prev)
        if i==0:check(data==begin,'initial state or basis')
        change=(dict(year=prev,source=hashlib.sha256(begin).hexdigest(),identical=True,factor=R(1))
                if data==begin else transition(data,begin))
        check(data[:STATE]==begin[:STATE] and change['year']==prev,'changed physical data')
        if production:raw.extend(provenance(folder,rr,r,i==0))
        data=checkpoint(folder,r['through'])
        r['end_sha256']=hashlib.sha256(data).hexdigest()
        prev=r['through']
        spec,coeff=(integrated_weights(rr) if method=='mean' else weights(rr,method))
        groups.append((change,spec,coeff,rr,r))
        raw.extend(folder/name for name in ('run.log','annual.bin'))
        raw.extend(folder.glob('t*.bin'))
    return groups,raw

def compare_chain(paths,groups,rho,save=None,optimize=False):
    """Bound Q times the same initial displacement plus the accumulated remainder."""
    ops,end,q=transitions(paths,groups)
    if optimize:
        check(simulate(groups,ops,0) is not None,'comparison at zero failed')
        grid=10**36
        lo,hi=0,1
        while simulate(groups,ops,R(hi,grid)) is not None:
            lo,hi=hi,hi*16
        while hi>lo+1:
            mid=(lo+hi)//2
            if simulate(groups,ops,R(mid,grid)) is not None:lo=mid
            else:hi=mid
        rho=R(lo,grid)
    seq=simulate(groups,ops,rho)
    check(seq is not None,'radius test inconclusive')
    comp=verify(groups,ops,rho,seq,save)
    return comp,ops,end,q

def report(paths,prefix=False,rho=R('1e-27'),method='mean',production=False,
           save=None,optimize=False):
    check(isinstance(rho,(int,R)) and rho>=0,'radius')
    prove()
    groups,raw=prepare(paths,method,prefix,production)
    comp,ops,end,q=compare_chain(paths,groups,rho,save,optimize)
    rr=[row for g in groups for row in g[3]]
    orbits,dist=elements(rr,comp)
    files=[g[-1] for g in groups]
    years=files[-1]['through']
    check(sum(1 for _ in records(paths,files,save=True))==years+1,'annual series length')
    check(all((p/'annual.bin').stat().st_size==REC.size*(1+f['through']-f['start'])
              for p,f in zip(paths,files)),'unsummarized observations')
    B=max(r['B'] for r in rr); C=max(r['C'] for r in rr)
    uniform=None
    if all(g[0]['identical'] for g in groups):
        # Also compare with the original fixed constants, including on SS9A.
        safe=allowance(years,B,C,EB,DB,R('2e-19'))
        if safe['feasible'] and comp['rho']<=safe['rho_max']:
            uniform=compare(B,C,years,comp['rho'],R('2e-19'))
    r=dict(model='SS9-1969',evidence='external integer execution and rational comparison',
           direction='forward',method=method,complete=all(f['complete'] for f in files),
           files=files,years=years,blocks=len(rr),steps=sum(row['steps'] for row in rr),
           half_steps=sum(row['half'] for row in rr),frame_bounds=[B,C],
           maximum_inverse_defect=max(row['d'] for row in rr),
           rho=str(comp['rho']),comparison=comp,uniform=uniform,orbits=orbits,distances_AU=dist)
    return r,raw,groups,ops,end,q

if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path)
    a.add_argument('--prefix',action='store_true')
    a.add_argument('--production',action='store_true')
    a.add_argument('--rho',type=R,default=R('1e-27'))
    a.add_argument('--method',choices=('plain','sharp','distances','mean'),default='mean')
    a.add_argument('--optimize',action='store_true',help='find and verify a sufficient initial radius')
    a.add_argument('--save',type=Path)
    a.add_argument('--exact',action='store_true')
    args=a.parse_args()
    result=report(args.paths,args.prefix,args.rho,args.method,args.production,args.save,args.optimize)[0]
    print(json.dumps(result if args.exact else to_float(result),indent=2,default=str))
