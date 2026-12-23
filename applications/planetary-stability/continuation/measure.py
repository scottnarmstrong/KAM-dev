"""Three annual tests on data already validated by chain.report.

The arithmetic is the same as in validate/{order,near,jacobi}.py.
Only the report argument changes. test_chain checks the original APIs.
"""
import math
from fractions import Fraction as R
from annual import records
from report import NAMES,PAIRS,check,sqrtlo,sqrthi,up,down
from interval import UNIT
from near import norm_bounds,bounds,cubic,row_at,subdivide
from jacobi import jacobi_row,rates,relative,GRID

def separation(paths,r):
    check(r['comparison']['vertex']<=R('1e-15'),'annual conversion')
    n=len(r['orbits'])
    elt=r['orbits']
    radial=[*zip(range(1,8),range(2,9)),(7,9)]
    axis=list(zip(range(1,9),range(2,10)))
    name=lambda i,j:f'{NAMES[i]} / {NAMES[j]}'
    gaps=lambda term,pairs:{name(i,j):elt[NAMES[j]][term][0]-elt[NAMES[i]][term][1] for i,j in pairs}
    d=gaps('r_AU',radial);a=gaps('a_AU',axis)
    # Use the same error at both ends of a displacement, even for the Sun.
    links=[(3*i,3*j) for i,j in PAIRS]
    small=[None]*len(links)
    for row in records(paths,r['files'],save=True):
        t=row[0]
        q=(0,0,0)+row[1:28]
        for k,(i,j) in enumerate(links):
            x=abs(q[i]-q[j])+256
            y=abs(q[i+1]-q[j+1])+256
            z=abs(q[i+2]-q[j+2])+256
            s=x*x+y*y+z*z
            if small[k] is None or s<small[k][0]:small[k]=(s,t)
    check(t==r['years'],'samples end')
    tab={}
    for (i,j),(s,t) in zip(PAIRS,small):
        lo=r['distances_AU'][name(i,j)][0]
        hi=up(sqrthi(R(s,1<<112)))
        check(0<lo<=hi,'distance bounds inconsistent')
        tab[name(i,j)]=dict(lower=lo,upper=hi,witness_year=t)
    neighbors={}
    for i in range(1,10):
        zs={NAMES[j]:tab[name(*sorted((i,j)))] for j in range(1,10) if j!=i}
        k=min(zs,key=lambda k:zs[k]['upper'])
        if all(z['lower']>zs[k]['upper'] for t,z in zs.items() if t!=k):
            neighbors[NAMES[i]]=k
    return dict(model=r['model'],files=r['files'],years=r['years'],
        heliocentric_radial_intervals_separate_except_neptune_pluto=min(d.values())>0,
        heliocentric_axis_intervals_separate=min(a.values())>0,
        radial_separation_AU=d,axis_separation_AU=a,minimum_distance_AU=tab,
        closest_other_planet_over_full_interval=neighbors,
        closest_planetary_pair=min(((t,z) for t,z in tab.items() if not t.startswith('Sun / ')),
           key=lambda p:p[1]['upper'])[0] if min(v['upper'] for t,v in tab.items() if not t.startswith('Sun / '))<
           sorted(v['lower'] for t,v in tab.items() if not t.startswith('Sun / '))[1] else None)

def near(paths,rep,depth=7):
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

def jacobi(paths,rep):
    check(rep['comparison']['vertex']<=R('1e-15'),'annual slack')
    safe=rates(rep)
    low={};high={};init={}
    for row in records(paths,rep['files'],save=True):
        year=row[0]
        for j,k,h in jacobi_row(row,1 if year==0 else 6):
            if year==0:init[j]=[R(GRID,h),R(GRID,k)]
            if j<6:continue
            if j not in low or k<low[j][0]:low[j]=(k,year)
            if j not in high or h>high[j][0]:high[j]=(h,year)
    check(year==rep['years'],'annual end')
    result={}
    for i in range(1,10):
        d=safe[i]
        l,r=d['indirect_inverse_axis']
        extra={}
        if i>=6:
            a,b0=R(low[i][0],GRID),R(high[i][0],GRID)
            extra=dict(annual_a_AU=[down(1/b0),up(1/a)],
                annual_min_max_candidate_years=[high[i][1],low[i][1]])
            off=d['drift_in_1_over_a']
            l=max(l,a-off);r=min(r,b0+off)
        check(0<l<=r,'Jacobi inverse axis')
        axis=[down(1/r),up(1/l)]
        plus=relative(axis,init[i])
        result[NAMES[i]]=dict(initial_a_AU=[down(init[i][0]),up(init[i][1])],a_AU=axis,
            **plus,**extra)
    maximum=max(v['max_abs_percent'] for v in result.values())
    spread=max(v['range_percent_of_minimum'] for v in result.values())
    return dict(model=rep['model'],files=rep['files'],years=year,order=NAMES,
            axes=result,maximum_percent_from_epoch=maximum,maximum_percent_full_range=spread,
            all_changes_below_one_percent=maximum<1,all_ranges_below_one_percent=spread<1,
            estimates_scaled={NAMES[i]:x for i,x in safe.items()})
