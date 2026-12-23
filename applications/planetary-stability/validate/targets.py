"""Separate checked local thresholds, elapsed years and conditional future designs."""
from pathlib import Path
import math,json,sys,argparse
from fractions import Fraction as R
from majorants import G,H,K,U,V,EB,DB,check,to_float
from report import BASE,up,down,joint
from integrated import charge,constants,bounds,parameters
from sharp import constants as point
from majorants import prove

# These rational numbers must agree with SS9/Designs and SS9/LongDesign.
DESIGNS={
  'short_confinement':(125000,3,80000000,EB,DB,None,None,R('2e-19'),R('1e-27')),
  'million_confinement':(1000000,4,10**9,R('6e-39'),R('8e-18'),None,None,R('2e-21'),R('4e-31')),
  'ten_million_of_mesh':(10000000,4,2*10**9,EB,DB,R('8e-42'),R('6e-19'),R('8e-23'),R('5e-33'))}
def scalar(name,years=None):
    t,B,c,E,D,e,d,r,rho=DESIGNS[name]
    if years is not None:
        check(name=='short_confinement' and 0<years<=190000,'extension duration')
        t=years
    par=dict(G=G,Q=R(80),sup_E=E,D=d or D,E=e or E)
    first=c*(rho+U)
    delta=charge(par,32*t,B,c,r)
    p,q=constants(par,B)
    check(first+delta<=r and p*r+q<R('.001') and B*r+8*U<R('1e-4') and E<=R('1e-4'),
          'target arithmetic')
    return dict(years=t,B=B,C=c,point_E=E,point_D=D,integral_E=e,integral_D=d,cap=r,rho=rho,
       initial=first,increment=delta,usage=(first+delta)/r,vertex=B*r,position=p*r+q)
def analyze(paths,prefix=False,frame=BASE/'inputs/frame.txt'):
    blocks,files=joint(paths,prefix,frame)
    years=files[-1]['through']
    p=bounds(blocks)
    q=prove(p['tails'])
    e,d=point(p['B'],p['tails'])
    e,d=min(q['E'],e),min(q['D'],d)
    seen=dict(B=p['B'],C=p['C'],point_E=up(e,10**48),point_D=up(d,10**28),integral_E=p['E'],integral_D=p['D'])
    out={}
    for name in DESIGNS:
        design=scalar(name)
        ratios={k:up(v/design[k],10**10) for k,v in seen.items() if design[k] is not None}
        passed=max(ratios.values())<=1
        exact=years==design['years'] and all(z['complete'] for z in files)
        out[name]=dict(design=design,observed_to_allowed=ratios,thresholds_on_observed_part=passed,
            required_years_remaining=max(0,design['years']-years),matches_duration_and_complete=exact,
            complete_summary_pass=passed and exact)
    extension=dict(maximum_years=190000,design_at_limit=scalar('short_confinement',190000),
        within_limit=years<=190000,
        design_at_observed_time=scalar('short_confinement',years) if years<=190000 else None,
        complete_summary_pass=years<=190000 and all(z['complete'] for z in files)
            and out['short_confinement']['thresholds_on_observed_part'])
    return dict(model='SS9-1969',years=years,files=files,observed=seen,targets=out,extension_inertial=extension,
        scope='External arithmetic only. A shorter run tests thresholds on that part, with no inference about future coverage.')
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--frame',type=Path,default=BASE/'inputs/frame.txt');a.add_argument('--exact',action='store_true')
    o=a.parse_args()
    res=analyze(o.paths,o.prefix,o.frame)
    print(json.dumps(res if o.exact else to_float(res),default=str,indent=2))
