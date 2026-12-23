"""A moving basis, with the time and rotation shear removed continuously.

The central return, including the spatial derivative, is supplied by the
HR 8799 twist calculation. All bounds in this module use Arb enclosures.
Only the reduced center-of-mass variables are used, in the order
(q_xy,v_xy,q_z,v_z). No energy, tilt, momentum, or planar restriction.
"""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'twist'))
from homological import (A,AM,Z,ZM,ID,check,DIR,digest,nodes,norm,entry,eps,rational,
        HP,GAUSS,WIDTH,BITS,POINTS,PANELS,ROWS,distinguish,fixed,level_inverse,generators)
from levels import complete_return
from fractions import Fraction as R
PERIOD=75
YEAR=R('5.50607305577')
LENGTH=36
SCALES=[500,150,2,8,800,90,54,39,105,66,3,5,9,7]
ARCHIVE=DIR/'panels'

def verify_archive():
    # The two binary reproductions are required for the full check.
    for line in (DIR/'panels.sha256').read_text().splitlines():
        h,path=line.split('  ')
        check(digest(DIR/path)==h,'panel input '+path)


def floquet(scales=SCALES):
    verify_archive()
    status,x,a,M,V=fixed(ARCHIVE,power=50)
    check(R(status['derivative'])<R('2e-32'),'derivative allowance')
    complete_return(x)
    modes,divisors=distinguish(M,V,a)
    gen=generators(x)
    f,g=gen['f'],gen['g']
    U=level_inverse(M,gen)
    check(len(scales)==14 and all(s>0 for s in scales),'positive frame weights')
    # The two dropped rows follow from invariance of energy and L_z.
    # Columns 14,15 are derivatives with respect to the integral levels.
    blocks=[];shears=[];lams=[]
    for k,H in enumerate((M,V)):
        basis=[];diagonal=[]
        h=H.nrows()
        L=AM(h,h)
        if k==0:
            check(tuple(ROWS)==tuple(i for i in range(16) if i not in (8,15)),'level rows')
            basis=[(scales[0]*f).entries(),(scales[1]*g).entries()]
            for j in (0,1):
                basis.append([scales[j+2]*U[i,14+j] for i in range(h)])
                for i in (0,1):
                    L[i,j+2]=-U[16+i,14+j]*scales[j+2]/(PERIOD*scales[i])
            diagonal=[Z(1)]*4
        for j in (range(6) if k==0 else range(6,10)):
            c=modes[j]['column']*scales[j+4]
            t=modes[j]['value']
            diagonal.extend([t,t.conjugate()])
            basis.extend([c.entries(),c.conjugate().entries()])
        X=ZM(basis).transpose()
        Xinv=X.inv()
        check(norm(Xinv)<100 and norm(X)<10**5,'frame nonsingular')
        Lambda=ZM([[diagonal[i]*int(i==j) for j in range(h)] for i in range(h)])
        residual=H*X-X*Lambda*(ID(h)+PERIOD*L)
        check(residual.contains(ZM(h,h)) and entry(residual)<A('1e-14'),'return action')
        check(norm(L*L)==0,'nilpotent shear')
        blocks.append(X);shears.append(L);lams.append(diagonal)
    return blocks,shears,lams

def interpolation():
    """Recover positions and velocities of the variational columns at a panel center.

    The functions are bounded by 4100 on the disk of radius 5 in panel units.
    Interpolation is exact on polynomials of degree through 33. Taylor tails
    and sample errors are charged explicitly to the recovered values.
    """
    check(HP==8 and GAUSS==34 and PANELS==600 and WIDTH==24 and BITS==176 and
          POINTS==168,'archived format')
    z,_=nodes(GAUSS)
    D=AM([[t**j for j in range(GAUSS)] for t in z])
    W=AM([[A((1,-j)) for j in range(GAUSS)],
          [A((HP*j,1-j)) for j in range(GAUSS)]])*D.inv()
    check(entry(W*D-AM([[A((1,-j)) for j in range(GAUSS)],
          [A((HP*j,1-j)) for j in range(GAUSS)]]))<A('1e-35'),'interpolation identities')
    e=A(4100)/5**GAUSS
    y=A(1)/5
    trunc=e/(1-y)
    velocity=HP*e*(GAUSS/(1-y)+y/(1-y)**2)
    sample=A('2e-32')+A((1,1-BITS))+A('1e-70')
    error=norm(W)*(trunc+sample)+trunc+velocity
    check(error<A('1e-16'),'derivative interpolation error')
    return W,eps(error)

def midpoints(state=False):
    """Include the planar state as the last entry when requested."""
    W,e=interpolation()
    with (ARCHIVE/'gauss.bin').open('rb') as src:
        for i in range(PANELS):
            raw=src.read(POINTS*GAUSS*WIDTH)
            check(len(raw)==POINTS*GAUSS*WIDTH,'Gauss records')
            data=AM([[A((int.from_bytes(raw[k:k+WIDTH],'little',signed=True),-BITS))
                     for k in range(t,t+POINTS*WIDTH,WIDTH)]
                     for t in range(0,len(raw),POINTS*WIDTH)])
            vals=(W*data).tolist()
            def reshape(a,n):
                return AM([[x+e for x in r[a+l:a+l+n]] for r in vals
                              for l in range(0,n*n//2,n)])
            mats=[reshape(8,16),reshape(136,8)]
            if state:mats.append(AM([[x+e] for r in vals for x in r[:8]]))
            yield A((2*i+1,-4)),mats
        check(not src.read(1),'end of Gauss records')

def frames(X,L,state=False):
    for t,matrices in midpoints(state):
        basis=[m*x*(ID(x.nrows())-t*l)
               for x,l,m in zip(X,L,matrices[:2],strict=True)]
        yield t,basis,matrices

def sup(M):
    return [sum(t.abs_upper() for t in r).upper() for r in M.tolist()]

def inverse(M):
    """Use a midpoint inverse, then bound the norm of the correction."""
    q=M.mid().inv().mid()
    d=norm(ID(M.nrows())-q*M)
    check(d<A('1e-10'),'inverse residual')
    return q,norm(q)*d/(1-d)

def constants(scales=SCALES):
    X,L,lam=floquet(scales)
    B=[A(0),A(0)];C=[A(0),A(0)]
    initial=max(norm(x.inv()) for x in X)
    u,v=[scales[i]*s for i,s in enumerate(sup(L[0])[:2])]
    for i,(t,basis,_) in enumerate(frames(X,L)):
        for k,m in enumerate(basis):
            q,d=inverse(m)
            B[k]=max(B[k],norm(m));C[k]=max(C[k],norm(q)+d)
    check(i+1==PANELS,'all 600 panels required')
    return B,C,initial,max(norm(l) for l in L),u,v

if __name__=='__main__':
    for w in constants():
        print([float(z) for z in w] if isinstance(w,list) else float(w))
