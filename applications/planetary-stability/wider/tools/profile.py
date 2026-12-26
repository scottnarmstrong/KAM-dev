#!/usr/bin/env python3
"""Propose 54 independent half-widths. A separate integer check certifies them."""
from certificate import *
from fractions import Fraction
import json

def propose(p,t):
    import numpy as np
    # Maximize the sum of log widths with a floor of 1e-28. Two caps split
    # the budget in proportion to the uniform box, with slack for rounding.
    A=np.abs(np.array(p+t,dtype=float))/float(U)
    A[:,27:]/=32
    caps=np.array([17490471*104.64]*54+[171654111*104.64]*54)
    floor=100.
    room=caps-floor*A.sum(axis=1)
    assert room.min()>0
    S=A/room[:,None]
    length=1/S.max(axis=0)
    S*=length
    offset=floor/length
    x=np.full(N,0.01)
    for mu in [1.,.2,.04,.008,.0016,.00032,.000064,1e-5,1e-6,1e-7]:
        def loss(v):
            slack=1-S@v
            if (v<=0).any() or (slack<=0).any():
                return float('inf')
            return -np.log(v+offset).sum()-mu*(np.log(v).sum()+np.log(slack).sum())
        for _ in range(80):
            d=1/(1-S@x)
            g=-1/(x+offset)+mu*(S.T@d-1/x)
            H=np.diag(1/(x+offset)**2+mu/x**2)+mu*S.T@(S*d[:,None]**2)
            step=np.linalg.solve(H,-g)
            if -step@g<1e-16:break
            lam=1.
            while loss(x+lam*step)>loss(x)+.01*lam*(step@g):
                lam/=2
                if lam<1e-11:break
            x+=lam*step
    return [int(math.floor(v)) for v in x*length+floor]

def generate(formal,profile):
    f=load(formal,'First')
    p=inverse(f)
    t=load(formal,'Total')
    w=propose(p,t) if profile=='propose' else json.loads(Path('tools/widths.json').read_text())
    assert len(w)==N and min(w)>=100
    if profile=='propose':
        Path('tools/widths.json').write_text(json.dumps(w)+'\n')
    scaled=[(32 if j<27 else 1)*x for j,x in enumerate(w)]
    a,b=[(weighted(m,scaled)+U-1)//U for m in (p,t)]
    assert Fraction(31*a+b,32*10**30)<=Fraction(747,10**22)
    print('weighted sums',a,b,'fraction of allowance',float(Fraction(31*a+b,32*747*10**8)))
    print('geometric mean half-width in AU or AU/year',math.exp(sum(map(math.log,w))/N)*1e-30)
    for i,name in enumerate(['Mercury','Venus','Earth–Moon','Mars','Jupiter','Saturn','Uranus','Neptune','Pluto']):
        axes=w[3*i:3*i+3]+w[27+3*i:30+3*i]
        print('|',name,'|',' | '.join(str(u) for u in axes),'|')
    body='def widths : Nat → Nat\n'+''.join(f'  | {i} => {x}\n' for i,x in enumerate(w))+'  | _ => 0\n\n'
    body+='def boxWeights (j : Nat) := uniform j * widths j\n\n'
    body+=f'def startWeight : Nat := {a}\ndef totalWeight : Nat := {b}\n\n'
    body+=certify('profile_inverse','weightedTest proposed boxWeights startWeight',14)+'\n\n'
    body+=certify('profile_total','weightedTest Later.data.total boxWeights totalWeight',14)
    lean('Weights','A different half-width in each physical component',body,['Inverse'])
    print("Physical image of the correlated frame box, projection half-widths")
    for i in range(9):
        print(i, ['%.6g'%(sum(abs(x) for x in f[j])*(32 if j>=27 else 1)*1.5e-22/U) for j in (*range(i*3,i*3+3),*range(27+i*3,30+i*3))])

if __name__ == '__main__':
    generate(Path(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else None)
