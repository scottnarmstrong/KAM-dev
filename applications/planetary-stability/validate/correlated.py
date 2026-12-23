"""Carry the initial displacement as a fixed vector through SS9 frame changes.

Write each frame coordinate as Q d + e, for one fixed epoch error d. Only
the remainder e incurs the norm of the change of frame. All Q and remainder
updates are tested by integer matrix products at the saved vertices.
"""
from pathlib import Path
from fractions import Fraction as R
import argparse,sys,hashlib,math,json
from report import BASE,up,check,sha,initial,to_float,elements,checkpoint
from rebase import DEN,K,mat,product,sub,scale,norm,nearest,identity,approximate_inverse,transition
from stitch import prepare
from majorants import U
from propagate import GRID,RATE,incr
from annual import records
from resonance import audit_samples

def test_matrix(F,P,A,Z):
    """Integer matrices at scales DEN, DEN, DEN^2, DEN respectively.
    Test F^{-1} A = Z + W with an infinity norm bound on W.
    """
    e=norm(sub(identity(DEN**2),product(P,F)))
    check(e*1000<DEN**2,'inverse residual')
    T=product(P,sub(A,product(F,Z)))
    error=R(norm(T),DEN*(DEN**2-e))
    return dict(matrix=R(norm(Z),DEN),residual=up(error,1<<112),
                 inverse_defect=up(R(e,DEN**2),1<<100))

def advance(raw,prev=None,Z=None):
    """Propose Q at the first state or a change of basis and bound the residual."""
    F=mat(raw)
    if prev is None:
        check(Z is None,'unexpected epoch matrix')
        A=identity(DEN**2)
    elif raw==prev:
        return Z,dict(matrix=R(norm(Z),DEN),residual=R(0),inverse_defect=None)
    else:
        check(Z is not None,'missing previous matrix')
        A=product(mat(prev),Z)
    P=approximate_inverse(F)
    Q=nearest(product(P,A),DEN**2)
    # Correct the proposed image. The error test below does not depend on
    # the number of these iterations or on their arithmetic.
    for _ in range(2):
        Q=sub(Q,nearest(product(P,sub(product(F,Q),A)),DEN**2))
    t=test_matrix(F,P,A,Q)
    return Q,t

def transitions(paths,groups):
    Z=None;prev=None;ops=[]
    for folder,g in zip(paths,groups):
        join,spec,w,blocks,info=g
        start=checkpoint(folder,info['start'])
        if prev is not None:
            v=transition(prev,start)
            check(v['factor']==join['factor'],'change of basis')
        else:check(info['start']==0,'epoch')
        Z,test=advance(start,prev,Z)
        ops.append(dict(**test,factor=join['factor']))
        prev=checkpoint(folder,info['through'])
    check(len(ops)==len(groups)==len(paths),'transition list')
    return ops,prev,Z

def start_bound(op,delta,carry):
    check(min(delta,carry,op['factor'],op['residual'],op['matrix'])>=0,'change of basis')
    linear=op['matrix']*delta
    error=op['residual']*delta+op['factor']*carry
    return linear,error

def simulate(groups,ops,rho):
    check(isinstance(rho,(int,R)) and rho>=0,'initial radius')
    result=[];carry=R(0);delta=rho+U
    for g,op in zip(groups,ops):
        _,spec,ww,_,_=g
        main,rest=start_bound(op,delta,carry)
        u=math.ceil((main+rest)*GRID)
        if u>spec['cap_limit']:return None
        seq=[u]
        for c in ww:
            v=u
            for _ in range(100):
                t=u+incr(c,v)
                if t>spec['cap_limit']:return None
                if t<=v:break
                v=t
            else:return None
            seq.append(v);u=v
        # The total increments over this stage are a bound on the
        # change of moving coordinates, preserving Q*d in each step.
        carry=R(u,GRID)-main
        result.append(seq)
    return result

def verify(groups,ops,rho,seqs,save=None):
    check(isinstance(rho,(int,R)) and rho>=0 and seqs and
          len(seqs)==len(ops)==len(groups),'radius list')
    carry=R(0);delta=rho+U;vertex=position=R(0);out=[]
    lines=[]
    for (join,spec,ww,rr,info),op,s in zip(groups,ops,seqs):
        check(len(ww)+1==len(s)==len(rr)+1,'block count')
        main,rem=start_bound(op,delta,carry)
        first=R(s[0],GRID)
        check(main+rem<=first,'initial transport')
        if save is not None:
            lines.append(f"STAGE {info['start']} {info['through']} {op['factor']} {op['matrix']} {op['residual']} {s[0]}")
        for (u,v),(a,b,c),r in zip(zip(s,s[1:]),ww,rr):
            check(0<=u<=v<=spec['cap_limit'] and a+b*v+c*v*v<=(v-u)*RATE,'increment')
            if save is not None:lines.append(f"{r['end']} {a} {b} {c} {v}")
        last=R(s[-1],GRID)
        carry=last-main
        p=spec['reach_p']*last+spec['reach_q']
        v=spec['max_B']*last
        check(0<=carry and p<R('1e-12') and v<=R('1e-15'),'tube')
        position=max(position,p);vertex=max(vertex,v)
        out.append(dict(stage=[info['start'],info['through']],join=join,comparison=spec,
            transport=op,initial=first,terminal=last,linear=main,initial_remainder=rem,
            terminal_remainder=carry,vertex=v,position=p))
    if save is not None:
        Path(save).write_text(f'SS9-LINEAR {GRID} {RATE} {rho}\n'+'\n'.join(lines)+'\n')
    return dict(rho=rho,initial=out[0]['initial'],terminal=last,remainder=carry,
                vertex=vertex,position=position,stages=out)

def analyze(paths,prefix=False,frame=BASE/'inputs/frame.txt',method='mean',
            rho=R('1e-31'),maximize=False,save=None,angles=False):
    groups=prepare(paths,frame,prefix,method)
    ops,_,_=transitions(paths,groups)
    if maximize:
        q=10**36
        check(simulate(groups,ops,0) is not None,'comparison cannot start at zero')
        lo,hi=0,1
        while simulate(groups,ops,R(hi,q)) is not None:lo=hi;hi*=8
        while hi-lo>1:
            mid=(hi+lo)//2
            if simulate(groups,ops,R(mid,q)) is None:hi=mid
            else:lo=mid
        rho=R(lo,q)
    z=verify(groups,ops,rho,simulate(groups,ops,rho),save)
    blocks=[r for g in groups for r in g[3]]
    orbits,dist=elements(blocks,z)
    r=dict(model='SS9-1969',method=method,complete=all(g[-1]['complete'] for g in groups),
       direction='forward',files=[g[-1] for g in groups],years=groups[-1][-1]['through'],
       steps=sum(r['steps'] for r in blocks),comparison=z,orbits=orbits,distances_AU=dist)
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
    res=analyze(o.paths,o.prefix,o.frame,o.method,o.rho,o.maximize,o.save,o.angles)
    print(json.dumps(res if o.exact else to_float(res),default=str,indent=2))
