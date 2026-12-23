"""Refine the comparison with recorded tail ceilings and row bounds.

A new horizon is ONLY a conditional design if the requested log doesn't
reach that date. All stated sufficient conditions are exact rationals.
"""
from pathlib import Path
from fractions import Fraction as R
import json,argparse
from majorants import K,H,G,M,U,V,b,CM,prove,check,to_float
from report import joint,BASE,up,down,report

def summary(paths,prefix):
    rr,files=joint(paths,prefix,BASE/'inputs/frame.txt')
    return dict(files=files,years=rr[-1]['end']//128,steps=sum(x['steps'] for x in rr),
        B=max(x['B'] for x in rr),C=max(x['C'] for x in rr),
        tails=[max(x) for x in zip(*(q['tail'] for q in rr))])

def constants(B,tails,threshold=13):
    p=prove(tails,threshold)
    if 'D0' not in p:return p['E'],p['D']
    ar,D0=p['ar'],p['D0']
    den=1-H**2*(8+ar)/2
    check(den>0,'linear majorant')
    y=((1+H)*B+H*8*K*V+H**2*D0/2)/den
    return p['E'],D0+ar*y

def allowance(T,B,C,E,D,cap=None):
    """For r+ <= r + h*rate(cap), optimize the cap and compute rho."""
    T,B,C,E,D=map(R,(T,B,C,E,D))
    check(T>0 and B>0 and C>0 and E>0 and D>0,'positive constants')
    g=32*T*C/G
    p=((1+H)*B)/G
    q=(H*8*U+H**2*E/2)/G
    # cap - 32*T*rate(cap) = -a*cap^2 + b0*cap - c
    a=g*80*p**2
    b0=1-g*(D+64*K*V+160*p*q)
    c=g*(E+64*U+80*q**2)
    if cap is None:cap=max(R(0),b0/(2*a))
    else:cap=R(cap)
    radius=((b0-a*cap)*cap-c)/C-U
    f=g*(E+64*U+(D+64*K*V)*cap+80*(p*cap+q)**2)
    check(C*(radius+U)+f==cap,'comparison identity')
    return dict(years=int(T),B=B,C=C,E=E,D=D,cap=cap,increment=f,
        position=p*cap+q,vertex=B*cap,rho_max=radius,
        feasible=radius>=0 and p*cap+q<R('.001') and B*cap<=R('1e-15'))

def measured(meta,cap=None,threshold=13):
    return allowance(meta['years'],meta['B'],meta['C'],*constants(meta['B'],meta['tails'],threshold),cap)

def planning(meta):
    results=[]
    for T,B,C in [(125000,3,80000000),(1000000,2,500000000),(1000000,4,1000000000),
                  (10000000,2,5000000000),(10000000,5,10000000000)]:
        for threshold in [13,7,0]:
            E,D=constants(B,meta['tails'],threshold)
            x=allowance(T,B,C,E,D)
            # Round sufficient floors in z, then recommended powers for tests.
            f=x['rho_max']
            results.append(dict(years=T,B=B,C=C,threshold=threshold,E=E,D=D,
                                cap=x['cap'],rho_max=f,feasible=x['feasible']))
    return dict(description='Conditional only. Assumes specified B and C, the observed tail powers, and the indicated mixed product threshold throughout the proposed interval.',designs=results)

def main():
    a=argparse.ArgumentParser()
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--exact',action='store_true');a.add_argument('--cap',type=R)
    a.add_argument('--design',action='store_true');o=a.parse_args()
    m=summary(o.paths,o.prefix)
    x=dict(log=m,measured=measured(m,o.cap))
    if o.design:x['planning']=planning(m)
    print(json.dumps(x if o.exact else to_float(x),default=str,indent=2))
if __name__=='__main__':main()
