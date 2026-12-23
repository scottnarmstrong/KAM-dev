"""Refine the global Neptune-Pluto minimum on replayed position polynomials.

First use near.py to enclose *all* possible minimizing times. Replay each
needed checkpoint range with an additional read-only export after each
accepted step. On the surviving pieces, isolate a zero of the true first
derivative and check strict convexity. A global endpoint can also win.
"""
from pathlib import Path
from fractions import Fraction as R
import argparse, json, os, hashlib, struct, tempfile, math
from report import BASE,check,report,sha,up,down,sqrtlo,sqrthi,to_float
from majorants import P,EB,H,U,b
from interval import I,UNIT,dot
from near import near
from replay import replay,slices,SS9,bytes_at

def plan(paths,meta,years,prefix,layout=SS9):
    """The necessary years must belong to complete ranges."""
    todo=set(years);parts=[]
    for path,desc in zip(paths,meta):
        m,segments=slices(path,prefix,layout)
        check(m['through']==desc['through'] and m['digest']==desc['digest'],'changed replay plan')
        for start,end,*_ in segments:
            matching=sorted(y for y in todo if start<=y<end)
            if matching:
                parts.append((path,start,end,matching))
                todo.difference_update(matching)
    check(not todo,'incomplete checkpoints for '+str(sorted(todo)))
    return parts

def extract(parts,dst,prefix,layout=SS9,exe=BASE/'build/trace',frame=BASE/'inputs/frame.txt'):
    dst.mkdir(parents=True,exist_ok=True)
    env=os.environ.copy()
    try:
        for folder,a,c,years in parts:
            file=dst/f'pieces-{a}-{c}.bin'; log=file.with_suffix('.json')
            check(not file.exists() and not log.exists(),'choose an empty directory')
            with tempfile.TemporaryDirectory(dir=dst) as name:
                tmp=Path(name)/'jets'
                os.environ.update(SS9_PIECES=str(tmp.resolve()),SS9_YEARS=','.join(map(str,years)))
                program=exe(folder) if callable(exe) else exe
                z,=replay(folder,[a],exe=program,frame=frame,prefix=prefix,layout=layout)
                check((z['start'],z['end'])==(a,c),'changed segment boundaries')
                z.update(years=years,sha256=sha(tmp))
                tmp.rename(file)
                log.write_text(json.dumps(z,indent=2)+'\n')
    finally:
        for k in ('SS9_PIECES','SS9_YEARS'):
            if k in env:os.environ[k]=env[k]
            else:os.environ.pop(k,None)

def get(source,a,c,years,dst,layout=SS9,extra_check=None):
    sy=layout.log[1]
    stride=layout.stride
    size=layout.record_bytes
    file=dst/f'pieces-{a}-{c}.bin'
    obj=json.loads(file.with_suffix('.json').read_text())
    check((obj['start'],obj['end'],obj['run'])==(a,c,source.name) and
          set(years)<=set(obj['years']) and sha(file)==obj['sha256'],'piece metadata')
    check(obj['years']==sorted(set(obj['years'])) and all(a<=y<c for y in obj['years']),'piece order')
    check(obj['left']==sha(source/f't{a}.bin') and obj['right']==sha(source/f't{c}.bin'),'replay endpoints')
    if extra_check:extra_check(source,a,c,obj)
    # Bind the original replay report to the current recorded extrema.
    rows=(source/'run.log').read_bytes().splitlines(keepends=True)
    data=b''.join(line for k in range(1,len(rows)-3,4)
        if rows[k].startswith(b'BLOCK ') and a*sy<=int(rows[k].split()[1])<c*sy
        for line in rows[k:k+4])
    check(obj['summaries']==hashlib.sha256(data).hexdigest(),'replayed block data')
    base=int(rows[0].split()[5])//sy
    check(base%stride==a%stride==c%stride==0,'unaligned samples')
    ann=bytes_at(source/layout.snapshot,(a-base)//stride*size,((c-a)//stride+1)*size)
    check(obj['annual']==hashlib.sha256(ann).hexdigest(),'replayed annual data')
    with file.open('rb') as f:
        for yr in obj['years']:
            t=yr*2*sy
            while t<(yr+1)*2*sy:
                u,e=struct.unpack('<QQ',f.read(16))
                check(u==t//2 and (e==3 or e==2 and t%2==0),'piece sequence')
                raw=f.read((P+3)*72)
                check(len(raw)==(P+3)*72,'piece length')
                l=R(t,2*sy)
                t+=1 if e==3 else 2
                if yr in years:yield l,R(t,2*sy),raw
        check(not f.read(1),'extra pieces')

def derivative_errors(rep):
    c=rep['comparison']
    z=c['position']
    d2=8*z+EB
    d1=c['vertex']+8*U+H*d2
    return tuple(math.ceil(2*u*UNIT) for u in (z,d1,d2))

def jets(raw,h):
    """Position, velocity and acceleration in scaled time."""
    axis=[[int.from_bytes(raw[i:i+24],'little',signed=True)
           for i in range(c*24,len(raw),72)] for c in range(3)]
    def dyadic(x):
        return I(x*UNIT//(1<<160),-((-x*UNIT)//(1<<160)))
    p=[[dyadic(x) for x in z] for z in axis]
    check(h in (R(1,4),R(1,8)),'piece width')
    def diff(p):
        return [[n*int(1/h)*x for n,x in enumerate(z) if n] for z in p]
    v=diff(p)
    return p,v,diff(v)

def eval_poly(p,u,error):
    a=p[-1]
    for x in reversed(p[:-1]):a=a*u+x
    return a.inflate(error)

def evaluate(piece,l,r,slack):
    a,c,poly=piece
    check(a<=l<=r<=c,'outside a replayed piece')
    x=I(math.floor((l-a)*UNIT/(c-a)),math.ceil((r-a)*UNIT/(c-a)))
    d,v,t=([eval_poly(p,x,e) for p in f] for f,e in zip(poly,slack))
    return dot(d,d),2*dot(d,v),2*(dot(v,v)+dot(d,t))

def root_candidates(jet,a,b0,slack,tol):
    s,ds,d2=evaluate(jet,a,b0,slack)
    if ds.lo>0 or ds.hi<0:return
    if b0-a<=tol:
        yield a,b0,s,ds,d2
        return
    m=(a+b0)/2
    yield from root_candidates(jet,a,m,slack,tol)
    yield from root_candidates(jet,m,b0,slack,tol)

def refine(paths,dst,prefix=False,run=False,precision=38,**options):
    rep=report(paths,prefix,**options)
    pre=near(paths,prefix,**options)
    return refine_on_grid(rep,pre,paths,dst,prefix,run,precision)

def refine_on_grid(rep,pre,paths,dst,prefix,run,precision,layout=SS9,length=1,
                   exe=BASE/'build/trace',frame=BASE/'inputs/frame.txt',extra_check=None):
    sy=layout.log[1]
    check((rep['model'],sy,length) in [('SS9-1969',128,1),('SJSUNP-1969',2,16)],'grid units')
    scale=R(sy,4)
    check(rep['model']==pre['model'] and [x['digest'] for x in rep['files']]==
          [x['digest'] for x in pre['files']],'preliminary minimum source')
    check(pre['years']==rep['years'] and pre['minimum_AU'][0]>0,'report changed or invalid minimum')
    check(12<=precision<=42,'time tolerance')
    parts=plan(paths,rep['files'],pre['possible_years'],prefix,layout)
    if run:extract(parts,dst,prefix,layout,exe,frame)
    slack=derivative_errors(rep)
    roots=[];pieces=[];bounds=pre['time_intervals_years']
    endpoints=[]
    nt=0
    for folder,start,end,years in parts:
        for l,r,raw in get(folder,start,end,years,dst,layout,extra_check):
            nt+=1
            keep=[(max(l,a),min(r,z)) for a,z in bounds if l<=z and r>=a]
            if not keep:continue
            g=(l,r,jets(raw,scale*(r-l)))
            pieces.append(g)
            for a,z in keep:
                for t in (0,rep['years']):
                    if a<=t<=z:
                        s,ds,d2=evaluate(g,t,t,slack)
                        endpoints.append((R(t),R(t),s,ds,d2))
                roots.extend(root_candidates(g,a,z,slack,b(-precision)))
    check(nt>=sy*len(pre['possible_years']),'incomplete jet set')
    candidates=roots+endpoints
    check(candidates,'no possible minimum')
    best=min(x[2].hi for x in candidates)
    candidates=[x for x in candidates if x[2].lo<=best]
    l=min(x[0] for x in candidates);r=max(x[1] for x in candidates)
    # Strict convexity on the full hull proves global uniqueness.
    covered=l;dmin=None
    for g in pieces:
        a,z=max(l,g[0]),min(r,g[1])
        if z<=a:continue
        check(a==covered,'gap in convexity test')
        d2=evaluate(g,a,z,slack)[2]
        dmin=d2.lo if dmin is None else min(dmin,d2.lo)
        covered=z
    check(covered==r and (r==l or dmin>0),'could not prove uniqueness')
    # A minimizing time in each candidate is within its half width of the
    # midpoint. Include endpoint and derivative errors in the range.
    lower=None
    upper=None
    for a,z,s,ds,d2 in candidates:
        g=next(p for p in pieces if p[0]<=a<=z<=p[1])
        m=(a+z)/2
        value=evaluate(g,m,m,slack)[0]
        loss=math.ceil(scale/2*(z-a)*max(abs(ds.lo),abs(ds.hi)))
        k=value.lo-loss
        lower=k if lower is None else min(lower,k)
        upper=value.hi if upper is None else min(upper,value.hi)
    lo=length*sqrtlo(R(lower,UNIT));hi=length*sqrthi(R(upper,UNIT))
    check(0<lo<=hi and pre['minimum_AU'][0]<=hi and lo<=pre['minimum_AU'][1],'minimum consistency')
    return dict(model=rep['model'],files=pre['files'],years=rep['years'],
        annual_test=pre,extractions=[json.loads((dst/f'pieces-{a}-{c}.json').read_text()) for _,a,c,_ in parts],
        relative_coordinate_slacks=[R(x,UNIT) for x in slack],pieces=nt,intersecting=len(pieces),
        minimum_unique=True,interior=(l>0 and r<rep['years']),
        domains_retained=len(candidates),distance_min_AU=[down(lo,10**18),up(hi,10**18)],
        time_years=[l,r],time_width_seconds=up((r-l)*31557600,10**12),
        squared_distance_curvature_scaled_lower=R(dmin,UNIT) if dmin else None)

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path)
    a.add_argument('--prefix',action='store_true');a.add_argument('--exact',action='store_true')
    a.add_argument('--dir',required=True,type=Path)
    a.add_argument('--extract',action='store_true',help='also replay selected ranges, potentially several minutes of CPU')
    a.add_argument('--precision',type=int,default=38)
    o=a.parse_args()
    res=refine(o.paths,o.dir,o.prefix,o.extract,o.precision)
    print(json.dumps(res if o.exact else to_float(res),default=str,indent=2))
