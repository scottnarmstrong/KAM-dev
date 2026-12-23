"""Run a numerical feasibility survey from an archived SS9 checkpoint."""
from decimal import Decimal as D, localcontext
import argparse, sys, json, subprocess, time, hashlib
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'src'),str(ROOT/'validate')]
from report import checkpoint,check,sha
from model import M,manifest
FLOW=ROOT/'build/million/survey'
GRID=ROOT/'inputs/model.json'
METRICS=('forward','inverse','sun_AU','pair_AU','outer_AU','speed','NP_AU')
SIGNS=np.array([1,1,-1,-1,1,1,-1])
N=54
REC=1+N+N*N

def unpack(source):
    def numbers(l,r,k,h):
        return [D(int.from_bytes(source[j:j+k],'little',signed=True))/(D(2)**h) for j in range(l,r,k)]
    with localcontext() as ctx:
        ctx.prec=70
        t=16+N*24
        x=numbers(16,t,24,160)
        f=numbers(t,len(source),16,96)
        return [[a,*f[N*i:N*(i+1)]] for i,a in enumerate(x)]


def emit(p,y):
    check(json.loads(GRID.read_bytes())==manifest(),'input')
    data=checkpoint(p,y)
    with localcontext() as ctx:
        ctx.prec=70
        g=[D(x.numerator)/D(x.denominator)/1024 for x in M]
    return '\n'.join(' '.join(map(str,row)) for row in [g,*unpack(data)])+'\n'


def save(path,data):
    with path.open('x') as out:json.dump(data,out,indent=2,allow_nan=False);out.write('\n')


def relative(path):
    return str(path.resolve().relative_to(ROOT))


def parse(d):
    meta=json.loads((d/'start.json').read_bytes())
    a,c,f,w=(meta[k] for k in ('start','through','frequency','window'))
    def take(name,size,cad,clock=True,multiplicity=1):
        raw=d/(name+'.f64')
        dates=np.array([a,*range(a+cad,c,cad),c] if clock else [*range(a+cad,c,cad),c],dtype=np.int64)
        check(raw.stat().st_size==8*size*len(dates)*multiplicity,'data length '+name)
        arr=np.fromfile(raw,dtype='<f8').reshape(-1,size)
        check(np.isfinite(arr).all(),name+' finite')
        if multiplicity==1:check(np.array_equal(arr[:,0],dates*f),'time grid '+name)
        return arr
    grid=take('orbit',1+N,5)
    knots=take('frames',REC,250)
    blocks=take('blocks',1+2*len(METRICS),25,False)
    events=take('extremes',REC,w,False,len(METRICS))
    check(np.array_equal(grid[np.searchsorted(grid[:,0],knots[:,0])],knots[:,:N+1]),'state grid')
    first=checkpoint((ROOT/meta['checkpoint']).parent,a)
    check(np.allclose(knots[0,1:].reshape(-1)[:N],
                      np.asarray(unpack(first),dtype='d')[:,0],atol=2e-15,rtol=0),'initial state')
    return meta,grid,knots,blocks,events


def summary(d):
    meta,grid,knots,blocks,events=parse(d)
    f=meta['frequency']
    k=len(METRICS)
    best=blocks[:,1:k+1]
    dates=blocks[:,k+1:]
    lower=np.r_[meta['start']*f,blocks[:-1,0]]
    check(np.all((lower[:,None]<=dates)&(dates<=blocks[:,0:1])),'extrema inside blocks')
    dates0=np.arange(meta['start'],meta['through'],meta['window'])*f
    ev=events.reshape(-1,k,REC)
    jj=np.arange(k)
    for i,y in enumerate(dates0):
        last=min(y+meta['window']*f,meta['through']*f)
        sub=(blocks[:,0]>y)&(blocks[:,0]<=last)
        winner=best[sub].argmax(axis=0)
        check(np.array_equal(dates[sub][winner,jj],ev[i,:,0]),'extreme dates')
        row=ev[i,:,1+N:].reshape(k,N,N)
        x=ev[i,:,1:28].reshape(k,9,3)
        pair=[np.linalg.norm(x[3,h]-x[3,j]) for h in range(9) for j in range(h)]
        values=np.array([np.linalg.norm(row[0],np.inf),np.linalg.norm(np.linalg.inv(row[1]),np.inf),
            np.linalg.norm(x[2],axis=1).min(),min(pair),np.linalg.norm(x[4],axis=1).max(),
            abs(ev[i,5,28:55]).max(),np.linalg.norm(x[6,7]-x[6,8])])
        check(np.allclose(values,SIGNS*best[sub][winner,jj],rtol=2e-6,atol=1e-14),'extreme values')
    winner=best.argmax(axis=0)
    return dict(model='SS9-1969',evidence='numerical screening, no interval guarantee',
        start=meta['start'],through=meta['through'],frequency=f,steps=(meta['through']-meta['start'])*f,
        inverse_stride=meta['inverse_stride'],extrema={s:dict(value=float(v),year=t/f)
        for s,v,t in zip(METRICS,SIGNS*best[winner,jj],dates[winner,jj],strict=True)})


def run(a):
    d=a.out
    check(a.window%25==0 and a.window>0,'window multiple of 25')
    check((a.through-a.start)>0,'duration')
    d.mkdir(exist_ok=False,parents=True)
    file=a.path/f't{a.start}.bin'
    (d/'start.txt').write_text(emit(a.path,a.start))
    inputs=[FLOW,Path(__file__),Path(__file__).with_suffix('.cpp'),file,GRID,d/'start.txt',
            ROOT/'src/model.py',ROOT/'validate/report.py']
    initial={relative(p):sha(p) for p in inputs}
    cmd=[relative(FLOW),relative(d/'start.txt'),relative(d),*map(str,
        [a.start,a.through,a.frequency,a.inverse_stride,a.window])]
    save(d/'start.json',dict(checkpoint=relative(file),start=a.start,through=a.through,
        frequency=a.frequency,inverse_stride=a.inverse_stride,window=a.window,
        command=cmd,evidence='floating-point feasibility survey',inputs=initial))
    t=time.monotonic()
    with (d/'progress.log').open('x') as o:subprocess.run(cmd,cwd=ROOT,stdout=o,check=True)
    res=summary(d)
    res['wall']=time.monotonic()-t
    check(all(sha(ROOT/k)==h for k,h in initial.items()),'source or start changed')
    res['data']={p.name:sha(p) for p in sorted(d.iterdir())}
    save(d/'result.json',res)
    print(json.dumps(res,indent=2))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    p.add_argument('start',type=int)
    p.add_argument('through',type=int)
    p.add_argument('out',type=Path)
    p.add_argument('--frequency',type=int,default=128)
    p.add_argument('--inverse-stride',type=int,default=1)
    p.add_argument('--window',type=int,default=1000)
    run(p.parse_args())
