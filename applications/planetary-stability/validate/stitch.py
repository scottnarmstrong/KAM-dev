"""Accumulate errors through complete SS9 runs with optional changes of basis.

At a change of basis only the matrix bytes may differ. The exact transition
factor is recomputed from the two checkpoints. No information from the
floating trajectory used to select the frames enters this calculation.
"""
from pathlib import Path
import math,sys,hashlib,argparse,json
from fractions import Fraction as R
from report import BASE,manifest,initial,checkpoint,elements,check,read,sha,to_float,up,down
from rebase import transition
from integrated import bounds,constants,charge
from propagate import GRID,RATE,weights,history,certify,force_coeff
from majorants import G,H,K,EB,DB,U,V
from annual import records
from resonance import audit_samples

def integrated_weights(rows):
    s=bounds(rows)
    g=s['G'];Q=s['Q'];E=s['E'];D=s['D']
    check(E<=EB and D<=DB,'integrated comparison parameters')
    out=[]
    for r in rows:
        k=r['C']*(r['end']-r['start'])/(4*g)
        p,q=constants(s,r['B'])
        a=math.ceil(k*(E+64*U+Q*q*q)*GRID*RATE)
        b=math.ceil(k*(D+64*K*V+2*Q*p*q)*RATE)
        d=math.ceil(k*Q*p*p*RATE/GRID)
        check(min(a,b,d)>0,'rounded coefficients')
        out.append((a,b,d))
    spec=dict(method='mean',E=E,D=D,L=s['L'],Q=Q,G=g,
        solar_radius=s['rs'],pair_radius=s['rp'],max_B=s['B'],max_C=s['C'],
        initial_C=rows[0]['C'],cap_limit=math.floor(GRID*R('1e-15')/s['B']))
    spec['reach_p'],spec['reach_q']=constants(s,s['B'])
    return spec,out

def prepare(paths,frame=BASE/'inputs/frame.txt',prefix=False,method='mean'):
    check(paths and json.loads((BASE/'inputs/model.json').read_text())==manifest(),'manifest')
    groups=[];prev=0;raw=initial(frame)
    for i,folder in enumerate(paths):
        rr,r=read(folder,prefix)
        check(r['start']==prev and r['through']>prev,'time sequence')
        start=checkpoint(folder,prev)
        if i==0:check(start==raw,'epoch data and frame')
        m=(dict(year=prev,identical=True,factor=R(1),source=sha(folder/f't{prev}.bin'))
           if start==raw else transition(raw,start))
        end=r['through']
        # A partial run needs a frozen copy ending at a checkpoint.
        raw=checkpoint(folder,end)
        r['end_sha256']=hashlib.sha256(raw).hexdigest()
        prev=end
        spec,w=(integrated_weights(rr) if method=='mean' else weights(rr,method))
        groups.append((m,spec,w,rr,r))
    return groups
def segments(groups,rho):
    check(type(rho) in (R,int) and rho>=0,'rho')
    out=[]
    for j,(change,spec,ww,rr,info) in enumerate(groups):
        if j==0:u=math.ceil((rho+U)*spec['initial_C']*GRID)
        else:u=math.ceil(change['factor']*out[-1][-1])
        seq=[u];high=spec['cap_limit']
        if u>high:return None
        for a,b,c in ww:
            v=u
            for _ in range(80):
                z=u+(a+v*(b+v*c)+RATE-1)//RATE
                if z>high:return None
                if z<=v:break
                v=z
            else:return None
            seq.append(v);u=v
        out.append(seq)
    return out

def verify(groups,rho,seqs,save=None):
    check(seqs is not None and len(seqs)==len(groups),'failed radius test')
    last=R(0);results=[];vertex=position=R(0)
    lines=[]
    for i,((join,spec,ww,rr,info),seq) in enumerate(zip(groups,seqs)):
        check(len(seq)==len(ww)+1==len(rr)+1,'radius list')
        t=R(seq[0],GRID)
        need=(rho+U)*spec['initial_C'] if i==0 else join['factor']*last
        check(t>=need>=0,'uncovered change of basis')
        if save is not None:lines.append(f"RUN {info['start']} {info['through']} {join['factor']} {seq[0]}")
        for (u,v),(a,b,c),item in zip(zip(seq,seq[1:]),ww,rr):
            check(0<=u<=v<=spec['cap_limit'] and a+b*v+c*v*v<=(v-u)*RATE,'invalid block increment')
            if save is not None:lines.append(f"{item['end']} {a} {b} {c} {v}")
        last=R(seq[-1],GRID)
        v=spec['max_B']*last
        p=spec['reach_p']*last+spec['reach_q']
        check(v<=R('1e-15') and p<R('1e-12'),'phase bound')
        vertex=max(vertex,v);position=max(position,p)
        results.append(dict(comparison=spec,join=join,initial=t,terminal=last,position=p,vertex=v))
    if save is not None:
        Path(save).write_text(f'SS9-PARTS {GRID} {RATE} {rho}\n'+'\n'.join(lines)+'\n')
    return dict(rho=rho,initial=results[0]['initial'],terminal=last,vertex=vertex,
                position=position,stages=results)

def analyze(paths,rho=R('1e-31'),method='mean',prefix=False,frame=BASE/'inputs/frame.txt',
            angles=False,save=None,maximize=False):
    groups=prepare(paths,frame,prefix,method)
    if maximize:
        q=10**36
        check(segments(groups,0) is not None,'comparison cannot start at zero')
        lo,hi=0,1
        while segments(groups,R(hi,q)) is not None:lo=hi;hi*=8
        while hi-lo>1:
            mid=(hi+lo)//2
            if segments(groups,R(mid,q)) is not None:lo=mid
            else:hi=mid
        rho=R(lo,q)
    seq=segments(groups,rho)
    comp=verify(groups,rho,seq,save)
    blocks=[r for g in groups for r in g[3]]
    orbits,dist=elements(blocks,comp)
    r=dict(model='SS9-1969',method=method,complete=all(g[-1]['complete'] for g in groups),
       direction='forward',files=[g[-1] for g in groups],years=groups[-1][-1]['through'],
       steps=sum(r['steps'] for r in blocks),comparison=comp,orbits=orbits,distances_AU=dist)
    recs=records(paths,r['files'],save=True)
    if angles:r['resonance']=audit_samples(r,recs)
    else:check(sum(1 for _ in recs)==r['years']+1,'annual records')
    return r
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path)
    a.add_argument('--frame',type=Path,default=BASE/'inputs/frame.txt')
    a.add_argument('--rho',type=R,default=R('1e-31'));a.add_argument('--maximize',action='store_true')
    a.add_argument('--method',choices=['plain','sharp','distances','mean'],default='mean')
    a.add_argument('--save',type=Path);a.add_argument('--exact',action='store_true')
    a.add_argument('--angles',action='store_true');a.add_argument('--prefix',action='store_true')
    o=a.parse_args()
    res=analyze(o.paths,o.rho,o.method,o.prefix,o.frame,o.angles,o.save,o.maximize)
    print(json.dumps(res if o.exact else to_float(res),default=str,indent=2))
