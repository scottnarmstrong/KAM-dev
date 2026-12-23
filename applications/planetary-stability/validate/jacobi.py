"""Bounds on the nine osculating Jacobi semimajor axes.

The ordering in this file is fixed. For example, Pluto is always last,
including when it lies closer to the Sun than Neptune. The gravitational
parameter includes both the body and every earlier mass. Use SS9 only.
"""
from pathlib import Path
from fractions import Fraction as R
import json,argparse,math
from report import MASS,NAMES,PAIRS,report,check,to_float,sqrtlo,sqrthi,up,down
from annual import records
from model import GM
from interval import I
from math import isqrt
MU=[m/1024 for m in MASS]
W=[int(m*10**6) for m in GM]
check(all(R(a,10**6)==z for a,z in zip(W,GM)),'mass integers')
GRID=1<<72
COORD=1<<56

def jacobi_row(row,start=1):
    """Enclose 1/a by integer endpoints on the common GRID at this date."""
    nq=sum(W[:start])
    weighted=[sum(W[i]*row[k+3*(i-1)+1] for i in range(1,start)) for k in (0,1,2,27,28,29)]
    for i in range(start,10):
        s=3*(i-1)+1
        dat=(*row[s:s+3],*row[27+s:30+s])
        if len(dat)!=6:raise ValueError('incomplete annual state')
        diff=[abs(nq*x-y) for x,y in zip(dat,weighted)]
        # The annual component errors are <=2^-49. We subtract a weighted
        # average with sum of absolute weights at most one.
        e=nq*(COORD>>48)
        low=[max(0,x-e)**2 for x in diff]
        high=[(x+e)**2 for x in diff]
        d2=(nq*COORD)**2
        rl,rh=sum(low[:3]),sum(high[:3])
        vl,vh=sum(low[3:]),sum(high[3:])
        check(rl>0,'nonpositive Jacobi radius')
        g=GSUM[i]
        # 2/r - v^2/g, with every floor or ceiling in integer arithmetic.
        a=isqrt(4*GRID**2*d2//rh)-(-(-vh*GRID*g.denominator//(d2*g.numerator)))
        b0=isqrt(4*GRID**2*d2//rl)+1-vl*GRID*g.denominator//(d2*g.numerator)
        check(0<a<=b0,'unbound at sample')
        yield i,a,b0
        nq+=W[i]
        weighted=[x+y*W[i] for x,y in zip(weighted,dat)]

GSUM=[sum(MU[:i+1]) for i in range(10)]

def rates(rep):
    """Estimate the perturbing force directly in Jacobi coordinates."""
    z=rep['orbits']
    radii={(i,j):rep['distances_AU'][f'{NAMES[i]} / {NAMES[j]}'] for i,j in PAIRS}
    def d(i,j):return radii[tuple(sorted((i,j)))][0]
    vmax=[R(0)]+[sqrthi((MU[0]+MU[i])*(2/d(0,i)-1/z[NAMES[i]]['a_AU'][1]))
                       for i in range(1,10)]
    qmax=[R(0)]+[radii[0,j][1] for j in range(1,10)]
    out={}
    for i in range(1,10):
        g=GSUM[i]
        w=[MU[j]/GSUM[i-1] for j in range(i)]
        check(sum(w)==1 and min(w)>0,'barycentric weights')
        r0=sum(w[j]*qmax[j] for j in range(i))
        v0=sum(w[j]*vmax[j] for j in range(i))
        l=d(0,i)-r0
        check(l>0,'radius shift')
        u=vmax[i]+v0
        def delta(j):
            a=d(i,j)
            return min(1/l**2+1/a**2, 2*(qmax[j]+r0)/min(a,l)**3)
        pin=g*sum(w[j]*delta(j) for j in range(i))
        pout=sum(MU[j]*(1/d(i,j)**2+sum(w[k]/d(k,j)**2 for k in range(i)))
                    for j in range(i+1,10))
        helio=MU[0]+MU[i]
        da=2*r0/(l*d(0,i))+(2*vmax[i]*v0+v0*v0)/g+vmax[i]**2*(1/helio-1/g)
        horbit=z[NAMES[i]]['a_AU']
        out[i]=dict(position_shift=up(r0),velocity_shift=up(v0),radius=down(l),
              max_speed=up(u),perturbation=up(pin+pout,10**19),drift_in_1_over_a=up(32*u*(pin+pout)/g,10**19),
              change_from_heliocentric_in_1_over_a=up(da,10**19),
              indirect_inverse_axis=[down(1/horbit[1]-da,10**19),up(1/horbit[0]+da,10**19)])
    return out

def relative(v,initial):
    l,r=v
    a,b0=initial
    return dict(max_abs_percent=up(100*max(1-l/b0,r/a-1),10**9),
                range_percent_of_minimum=up(100*(r/l-1),10**9))

def jacobi(paths,prefix=False,**options):
    rep=report(paths,prefix,**options)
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
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--exact',action='store_true')
    opt=a.parse_args()
    res=jacobi(opt.paths,opt.prefix)
    print(json.dumps(res if opt.exact else to_float(res),default=str,indent=2))
