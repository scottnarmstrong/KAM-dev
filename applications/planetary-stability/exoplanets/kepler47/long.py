"""Join K47 runs by verified changes of the tangent basis at whole years."""
from report import *
import numpy as np
from train import advice
import tempfile, subprocess as sp
from configure import generate

DEN=1<<96
STATE=16+24*K

def matrix(data):
    check(len(data)==STATE+16*K*K,'matrix byte count')
    a=[int.from_bytes(data[i:i+16],'little',signed=True) for i in range(STATE,len(data),16)]
    return [a[i:i+K] for i in range(0,len(a),K)]

def square(a):
    check(len(a)==K and all(len(r)==K and all(type(z)==int for z in r) for r in a),'integer matrix')
    return a
def product(a,b):
    cols=list(zip(*square(b)))
    return [[sum(x*y for x,y in zip(r,c)) for c in cols] for r in square(a)]
def sub(a,b):
    return [[x-y for x,y in zip(r,c)] for r,c in zip(square(a),square(b))]
def eye(z):
    return [[int(i==j)*z for i in range(K)] for j in range(K)]
def nearest(a):
    return [[(x+DEN//2)//DEN for x in r] for r in square(a)]
def norm(a):
    return max(sum(map(abs,r)) for r in square(a))
def scaled(a):
    return [[round(float(x)*DEN) for x in r] for r in a]
def approx(a):
    return np.array(a,float)/float(DEN)

def inverse(a):
    p=scaled(np.linalg.inv(approx(a)))
    for _ in range(3):
        q=product(sub(eye(2*DEN**2),product(p,a)),p)
        p=[[round(R(x,DEN**2)) for x in r] for r in q]
    return p

def join(a,b):
    check(a[:STATE]==b[:STATE],'nominal state or date mismatch')
    prev,cur=matrix(a),matrix(b)
    P=inverse(cur)
    rem=norm(sub(eye(DEN**2),product(P,cur)))
    check(rem*1000<DEN**2 and 0<norm(cur)<=64*DEN,'unusable new frame')
    C=R(norm(P)*DEN,DEN**2-rem)
    check(C<2**32,'inverse')
    ratio=R(norm(product(P,prev)),DEN**2-rem)
    if a==b:ratio=min(R(1),ratio)
    return dict(bound=up(ratio,10**12),B=up(R(norm(cur),DEN),10**12),
                C=up(C,10**12),inverse_defect=up(R(rem,DEN**2),10**28))

def propose(folder,size=.15):
    p=folder/'run'
    rows=read(p/'run.log')
    start,stop=rows[0]['start'],rows[-1]['stop']
    years=np.unique(np.linspace(start,stop,min(stop-start+1,500),dtype=int))
    H0=np.array([approx(matrix(checkpoint(p,int(i)))) for i in years])
    change,info=advice(H0,1,True)
    change=scaled(change*(size/info['B']))
    old=checkpoint(p,stop)
    newmat=nearest(product(matrix(old),change))
    check(norm(newmat)<=8*DEN,'candidate')
    new=old[:STATE]+b''.join(z.to_bytes(16,'little',signed=True) for r in newmat for z in r)
    return stop,new,join(old,new)

def same_sources(folder):
    with tempfile.TemporaryDirectory() as d:
        generate(Path(d))
        check((Path(d)/'sources.sha256').read_bytes()==(folder/'sources.sha256').read_bytes(),'solver source')
        check((Path(d)/'model.json').read_bytes()==(folder/'model.json').read_bytes(),'model')

def load(paths,check_hashes=True):
    end=0
    prev=None
    allrows=[]
    segments=[]
    for folder in paths:
        if check_hashes:
            same_sources(folder)
            sp.run(['sha256sum','-c','--quiet','archive.sha256'],cwd=folder,check=True)
        p=folder/'run'
        rows=read(p/'run.log')
        check(rows[0]['start']==end and all(t['stop']-t['start']==1 for t in rows),'nonconsecutive reports')
        left=checkpoint(p,end)
        if prev is None:
            check(left==initial(folder/'input.txt'),'initial data')
            tr=None
        else:
            tr=join(prev,left)
        right=rows[-1]['stop']
        compare_annual(p,end,right)
        for t in range(end,right+1):checkpoint(p,t)
        prev=checkpoint(p,right)
        tails=tuple(map(max,zip(*(r['tails'] for r in rows))))
        E,D=defects(tails)
        segments.append(dict(start=end,stop=right,join=tr,E=E,D=D,
            B=max(r['B'] for r in rows),C=max(r['C'] for r in rows),
            steps=sum(r['n'] for r in rows),half=sum(r['half'] for r in rows),
            hash=hashfile(p/'run.log')))
        allrows+=rows
        end=right
    check(end>0,'empty run')
    return allrows,segments

def propagate(segments,rho):
    check(rho>=0,'negative radius')
    r=None
    result=[]
    for seg in segments:
        B,C,E,D=(seg[x] for x in ('B','C','E','D'))
        start=C*(rho+U) if r is None else r*seg['join']['bound']
        duration=(seg['stop']-seg['start'])*STEPS*H
        # First find a trial upper bound. Only the exact inequality
        # evaluated below is used for the proof.
        edge=OBS/(6*B)
        a=(1+H)*B/G
        c=(8*H*U+H**2*E/2)/G
        slope=duration*C/G
        linear=1-slope*(D+64*K*W+160*a*c)
        quad=slope*80*a*a
        check(linear>0,'linear growth')
        def need(x):return start+slope*(E+64*U+(D+64*K*W)*x+80*(a*x+c)**2)
        lo=R(0);hi=min(edge,linear/(2*quad))
        check(need(hi)<=hi,'comparison through year '+str(seg['stop']))
        for _ in range(85):
            mid=(lo+hi)/2
            if need(mid)<=mid:hi=mid
            else:lo=mid
        r=up(hi,10**50)
        reach=((1+H)*B*r+8*H*U+H*H*E/2)/G
        speed=B*r+8*U+H*(8*reach+E)
        growth=duration*C/G*(E+64*U+(D+64*K*W)*r+80*reach**2)
        check(start+growth<=r and max(reach,speed)<=OBS and E<=R('1e-4'),'segment hypotheses')
        result.append(dict(initial=up(start),radius=r,increase=up(growth),position=up(reach),velocity=up(speed)))
    return result

def analyze(paths,rho=None,check_hashes=True):
    allrows,segments=load(paths,check_hashes)
    if rho is None:
        for i in range(18,47):
            try:
                trial=R(10)**-i
                propagate(segments,trial)
            except ArithmeticError:continue
            rho=trial;break
        check(rho is not None,'no positive trial succeeded')
    control=propagate(segments,rho)
    return dict(model=desc(),years=segments[-1]['stop'],steps=sum(r['n'] for r in allrows),
          half_steps=sum(r['half'] for r in allrows),segments=segments,initial_box=rho,control=control,
          **observations(allrows))

def manifest(dest,include_report):
    files=sorted(list((dest/'run').glob('t*.bin'))+[dest/'run/run.log',dest/'run/annual.bin',
                 dest/'input.txt',dest/'model.json',dest/'sources.sha256'])
    if include_report:files+=sorted((dest/'report').glob('*.json'))
    (dest/'archive.sha256').write_text(''.join(f'{hashfile(f)}  {f.relative_to(dest)}\n' for f in files))

def extend(paths,dest,through,size):
    for p in paths:
        same_sources(p)
        sp.run(['sha256sum','-c','--quiet','archive.sha256'],cwd=p,check=True)
    check(not dest.exists() and 0<size<=1,'new directory and valid scale')
    start,left,meta=propose(paths[-1],size)
    check(start<through<=10**7,'end year')
    print('Join at',start,display(meta),flush=True)
    dest.mkdir(parents=True)
    for name in ('input.txt','sources.sha256','model.json'):
        (dest/name).write_bytes((paths[0]/name).read_bytes())
    point=dest/'initial.bin'
    point.write_bytes(left)
    p=dest/'run'
    p.mkdir()
    with tempfile.TemporaryDirectory() as d:
        from audit_jets import build
        tmp=Path(d)
        generate(tmp)
        check((tmp/'sources.sha256').read_bytes()==(dest/'sources.sha256').read_bytes(),'changed inputs')
        build(tmp/'driver.cpp',tmp/'run-k47',False,'-O3')
        command=[tmp/'run-k47',dest/'input.txt',str(through-start),'1','1',p,point]
        with (dest/'timing.log').open('xb') as err,(p/'run.log').open('xb') as log:
            sp.run(command,stdout=log,stderr=err,check=True)
    check(left==checkpoint(p,start),'rebase')
    same_sources(dest)
    manifest(dest,False)
    res=analyze([*paths,dest])
    check(res['years']==through,'target')
    write(res,dest/'report')
    manifest(dest,True)
    print('Through',through,'years',res['steps'],'steps',res['initial_box'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('paths',nargs='+',type=Path)
    p.add_argument('--extend',type=int)
    p.add_argument('--size',type=float,default=.15)
    p.add_argument('--rho',type=R)
    p.add_argument('--out',type=Path)
    a=p.parse_args()
    if a.extend:
        check(a.out is not None and a.rho is None,'extension takes an output directory')
        extend(a.paths,a.out,a.extend,a.size)
    else:
        ans=analyze(a.paths,a.rho)
        if a.out:write(ans,a.out)
        print(json.dumps({k:v for k,v in display(ans).items() if k!='model'},indent=2))
