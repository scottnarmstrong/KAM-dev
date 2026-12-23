"""Locate the global minimum of the Neptune-Pluto distance, with annual data.

All arithmetic in the tests uses rationals, integers or directed dyadic
intervals. A surviving list of whole years can be refined with near_jets.py.
"""
from pathlib import Path
from fractions import Fraction as R
import argparse, math,json
from report import MASS,NAMES,PAIRS,report,check,sqrtlo,sqrthi,up,down,to_float,BASE
from annual import records,coords,REC
from interval import I,UNIT,dot
from geometry import orbit_rates

def norm_bounds(rep,members=tuple(range(10))):
    """Bounds through the fourth derivative of the squared distance.
    Speeds are heliocentric. The common solar acceleration cancels when
    differencing two equations, including for any pair used internally.
    """
    mu=[m/1024 for m in MASS]
    check(tuple(members) in (tuple(range(10)),(0,5,6,7,8,9)),'orbit list')
    v={i:orbit_rates(rep['orbits'],i)['v'] if i else R(0) for i in members}
    pairs={z:rep['distances_AU'][f'{NAMES[z[0]]} / {NAMES[z[1]]}'] for z in PAIRS
           if z[0] in members and z[1] in members}
    def terms(i,j):
        yield i,j,mu[i]+mu[j]
        for k in members:
            if k not in (i,j):
                yield i,k,mu[k]
                yield j,k,mu[k]
    def lo(a,b):return pairs[tuple(sorted((a,b)))][0]
    def amax(i,j):
        return up(sum(w/lo(a,b)**2 for a,b,w in terms(i,j)),10**25)
    D=pairs[8,9][1]
    V=v[8]+v[9]
    A=amax(8,9)
    J=S=R(0)
    for i,j,z in terms(8,9):
        r,w,a=lo(i,j),v[i]+v[j],amax(i,j)
        J+=2*z*w/r**3
        S+=z*(2*a/r**3+6*w*w/r**4)
    L=2*(V**2+D*A)
    F=6*A*A+8*V*J+2*D*S
    return {k:up(val,10**24) for k,val in
            dict(d=D,v=V,a=A,jerk=J,snap=S,s2=L,s4=F).items()}

def interval_at(row):
    x,u=coords(row,8)
    y,v=coords(row,9)
    d=[b-a for a,b in zip(x,y)]
    w=[b-a for a,b in zip(u,v)]
    return dot(d,d),2*dot(d,w)

def cubic(row0,row1,width=32):
    """Cubic Hermite interpolation in Bernstein form on [0,1]."""
    a,b=interval_at(row0);c,d=interval_at(row1)
    return a,a+(b*width)/3,c-(d*width)/3,c

def halves(p):
    a,b,c,d=p
    u,v,w=(a+b)/2,(b+c)/2,(c+d)/2
    l,r=(u+v)/2,(v+w)/2
    m=(l+r)/2
    return (a,u,l,m),(m,r,w,d)

def subdivide(p,n):
    if n==0:
        yield p
    else:
        for q in halves(p):
            yield from subdivide(q,n-1)

def bounds(row):
    # The inputs are floors on grid 2^-56. Their true values are within
    # 2^-49. The difference error is thus at most 256 of these ulps.
    d=[abs(row[k+3]-row[k]) for k in (22,23,24)]
    return sum(max(0,x-256)**2 for x in d),sum((x+256)**2 for x in d)

def row_at(paths,files,year):
    for folder,item in zip(paths,files):
        if item['start']<=year<=item['through']:
            with (folder/'annual.bin').open('rb') as f:
                f.seek((year-item['start'])*REC.size)
                r=REC.unpack(f.read(REC.size))
                check(r[0]==year,'annual offset')
                return r
    raise ValueError('annual date outside logs')

def near(paths,prefix=False,depth=7,**options):
    rep=report(paths,prefix,**options)
    check(rep['comparison']['vertex']<=R('1e-15') and 0<=depth<=14,'annual data')
    bd=norm_bounds(rep)
    n=rep['years']
    # Stage 1. Screen out years by the distance from the linear interpolant.
    sheet=[]
    best=None
    for row in records(paths,rep['files'],save=True):
        l,u=bounds(row)
        sheet.append(l)
        if best is None or u<best:
            best,year=u,row[0]
    check(len(sheet)==n+1,'annual length')
    plenty=math.ceil(128*bd['s2']*2**112)
    grid=[k for k in range(n) if min(sheet[k],sheet[k+1])<=best+plenty]
    check(bool(grid),'empty set of candidate years')
    # Stage 2. Bound the exact squared distance by a cubic plus a remainder.
    # Subdivided Bernstein coefficients enclose the entire polynomial.
    den=2**depth
    err=math.ceil(bd['s4']*32**4*UNIT/384)
    hi=math.ceil(R(best*UNIT,2**112))
    prov=[]
    for k in grid:
        f=cubic(*(row_at(paths,rep['files'],t) for t in (k,k+1)))
        for j,c in enumerate(subdivide(f,depth)):
            x=min(z.lo for z in c)-err
            hi=min(hi,min(c[0].hi,c[-1].hi)+err)
            if x<=hi:prov.append((k*den+j,x))
    possible=[t for t,x in prov if x<=hi]
    check(possible,'no possible minimum')
    lo=min(x for t,x in prov)
    years=sorted({t//den for t in possible})
    union=[]
    for t in possible:
        if union and union[-1][1]==t:union[-1][1]=t+1
        else:union.append([t,t+1])
    return dict(model=rep['model'],files=rep['files'],years=n,annual_best_year=year,
          annual_upper_AU=up(sqrthi(R(best,2**112))),scaled_bounds=bd,
          screened_years=len(grid),linear_error_AU2=up(128*bd['s2']),
          cubic_error_AU2=up(R(err,UNIT)),depth=depth,possible_years=years,
          time_intervals_years=[[R(a,den),R(b,den)] for a,b in union],
          minimum_AU=[down(sqrtlo(R(lo,UNIT))),up(sqrthi(R(hi,UNIT)))])
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('paths',nargs='+',type=Path)
    a.add_argument('--prefix',action='store_true');a.add_argument('--exact',action='store_true')
    a.add_argument('--depth',type=int,default=7)
    o=a.parse_args()
    res=near(o.paths,o.prefix,o.depth)
    print(json.dumps(res if o.exact else to_float(res),default=str,indent=2))
