"""Rigorous angular alignment and radial crossing tests for Neptune and Pluto.

Angles in this file are differences in geometric heliocentric ecliptic
longitude. They do not use osculating mean longitudes.
"""
from pathlib import Path
import math,json,hashlib,argparse
from fractions import Fraction as R
from annual import records,coords
from report import MASS,NAMES,check,sqrtlo,sqrthi,up,down,to_float,report
from interval import I,UNIT,dot,norm
from resonance import PI_LO,PI_HI,angle_lower

HALF=16

def orbit_rates(table,i):
    g=(MASS[0]+MASS[i])/1024
    z=table[NAMES[i]]
    l,r=z['r_AU'];em,e=z['e'];a,A=z['a_AU'];s=z['sin_i_max']
    v=sqrthi(g*(2/l-1/A))
    ci=sqrtlo(1-s*s)
    h=sqrtlo(g*a*(1-e*e))
    H=sqrthi(g*A*(1-em*em))
    check(ci>0 and h>0,'projection or angular momentum')
    return dict(v=v,radial=up(g*e/h),vertical=up(v*s),angular=up(v/(l*ci)),
                radial_second=up(g*e/l**2+z['perturbation']),
                cos_i_min=ci,h_min=h,h_max=H,rmax=r,rmin=l)

def projected(row):
    x,v=coords(row,8)
    y,w=coords(row,9)
    X,Y=norm(x),norm(y)
    d=Y-X
    z=y[1]*x[0]-y[0]*x[1]
    c=(x[0]*y[0]+x[1]*y[1])/((x[0].sq()+x[1].sq())*(y[0].sq()+y[1].sq())).sqrt()
    rate=dot(y,w)/Y-dot(x,v)/X
    return d,z,c,rate,Y,y[2],y[2]-x[2]

def azimuth(row,i):
    q,_=coords(row,i)
    x,y=q[:2]
    c=x/(x.sq()+y.sq()).sqrt()
    l=angle_lower(min(R(1),c.upper))
    u=180-angle_lower(min(R(1),-c.lower))
    check(y.lo>0 or y.hi<0,'endpoint on longitude axis')
    return (l,u) if y.lo>0 else (360-u,360-l)

def lower_sign(x):
    return 1 if x.lo>0 else -1 if x.hi<0 else 0

def radial_floor(r0,r1,h,p,n,t):
    """Lower bound on the second derivative of r_P-r_N, or zero if inconclusive."""
    top=max(r0.upper,r1.upper)+p['radial_second']*h*h/8
    g=(MASS[0]+MASS[9])/1024
    if p['h_min']**2<=g*top:return R(0)
    return max(R(0),(p['h_min']**2-g*top)/top**3-t['perturbation']-n['radial_second'])

def radial_test(d0,d1,v0,v1,r0,r1,h,accel,dev,p,n,t):
    """Return a rigorous count or None for a time interval that needs refinement."""
    a0,a1=lower_sign(d0),lower_sign(d1)
    check(a0 and a1,'unresolved radial zero at vertex')
    if min(d0.lo,d1.lo)>dev or max(d0.hi,d1.hi)<-dev:return 0
    if (v0.lo>accel or v0.hi < -accel or v1.lo>accel or v1.hi < -accel
        or v0.lo+v1.lo>accel or v0.hi+v1.hi < -accel):
        return int(a0!=a1)
    # Near perihelion there is a separate strict convexity test. It uses
    # r'' = h_orbit^2/r^3 - g/r^2 plus the perturbation.
    lo=radial_floor(r0,r1,h,p,n,t)
    if lo<=0:return None
    if a0!=a1:return 1
    if a0<0:return 0
    # For equal positive endpoints, try a lower supporting quadratic
    # from each end, then the upper quadratic at an interior minimum.
    hi=p['radial_second']+n['radial_second']
    for d,v in ((d0,v0),(d1,-v1)):
        if v.lo>=0 or 2*lo*d.lower>v.lower**2:return 0
        if -hi*h<v.upper<0 and 2*hi*d.upper<v.upper**2:return 2
    return None

def geometry(paths,prefix=False,witness=None,**options):
    r=report(paths,prefix,**options)
    return geometry_samples(r,records(paths,r['files'],save=True),witness)

def geometry_samples(r,source,witness=None,stride=1,width=R(32),length=1):
    check(r['comparison']['vertex']<=R('1e-15'),'sample slack')
    check((stride,width,length) in [(1,32,1),(5,R(5,2),16)],'geometry units')
    half=width/2
    n=orbit_rates(r['orbits'],8);p=orbit_rates(r['orbits'],9)
    v=p['radial']+n['radial'];dv=p['radial_second']+n['radial_second']
    def least(t):return t['h_min']*t['cos_i_min']/t['rmax']**2
    w=up(max(p['angular']-least(n),n['angular']-least(p)),10**18)
    check(0<width*w<R('.2') and width*max(p['angular'],n['angular'])<1,'angular drift')
    huge=UNIT*128
    near={t:[0,huge,huge] for t in (0,5,10,20)}
    cuts={t:math.floor((1-(R(t,180)*PI_HI+half*w)**2/2)*UNIT) for t in near}
    cross=[];unknown=[];conj=[];prev=None;extra=[]
    ceiling=math.ceil(half*v*UNIT)
    accel=math.ceil(width*dv*UNIT)
    dev=math.ceil(width**2/8*dv*UNIT)
    inner=[0,-huge,huge,huge];wraps=[0,0];sides=None
    for k,row in enumerate(source):
        year=row[0]
        check(year==k*stride,'nonuniform grid')
        if not year:first=row
        # A continuous prograde longitude cannot cross the positive x-axis
        # twice on this sampling interval, or cross it from positive to negative y.
        check(min(abs(row[23]),abs(row[26]))>128,'longitude sign at sample')
        new=[row[23]>0,row[26]>0]
        if sides is not None:
            for j in range(2):wraps[j]+=int(not sides[j] and new[j])
        sides=new
        d,z,c,rate,rp,b,dz=projected(row)
        s=lower_sign(z)
        check(s or c.hi < 0,'unresolved projected conjunction at a vertex')
        if d.lo<=ceiling:
            inner=[inner[0]+1,max(inner[1],c.hi),min(inner[2],b.lo),min(inner[3],dz.lo)]
        for t,cut in cuts.items():
            if c.hi>=cut:
                cnt,dm,rm=near[t]
                near[t]=[cnt+1,min(dm,d.lo),min(rm,rp.lo)]
        if prev is not None:
            d0,s0,c0,rate0,rp0=prev
            if min(c0.lo,c.lo)>UNIT//2 and s0*s<0:
                check(s0>0 and s<0,'unexpected angular crossing direction')
                conj.append(year-stride)
            if min(c0.hi,c.hi)>UNIT//2 and s0*s<0:
                check(min(c0.lo,c.lo)>UNIT//2,'ambiguous longitude crossing')
            sign_change=lower_sign(d0)!=lower_sign(d)
            if sign_change:cross.append(year-stride)
            count=radial_test(d0,d,rate0,rate,rp0,rp,width,accel,dev,p,n,r['orbits']['Pluto'])
            if count is None:
                reason='possible extra reversal' if sign_change else 'possible tangency'
                unknown.append([year-stride,reason])
            elif count==2:
                check(not sign_change,'two crossings need equal signs')
                extra.append(year-stride)
            else:check(count==int(sign_change),'radial count inconsistent')
        prev=d,s,c,rate,rp
    check(year==r['years'],'sample end')
    sector={}
    for t,(count,dmin,rmin) in near.items():
        if not count:
            sector[t]=dict(empty=True)
            continue
        gap=R(dmin,UNIT)-half*v
        radius=R(rmin,UNIT)-half*p['radial']
        check(radius>0,'radius near conjunction')
        drift=p['h_max']/(radius*p['cos_i_min'])**2-n['h_min']*n['cos_i_min']/n['rmax']**2
        sector[t]=dict(candidate_samples=count,radial_gap_AU=down(length*gap),pluto_radius_AU=down(length*radius),
                       relative_angular_rate_upper=up(drift))
    # A crossing requires a candidate at one of its two annual endpoints.
    # Negative rate at every crossing precludes a second one during that year.
    if sector[0].get('empty'):check(not conj,'spurious conjunction')
    else:check(sector[0]['relative_angular_rate_upper']<0,'nontransverse angular tests')
    wind={}
    for j,k in enumerate([8,9]):
        l0,u0=azimuth(first,k)
        l1,u1=azimuth(row,k)
        low=wraps[j]+(l1-u0)/360
        high=wraps[j]+(u1-l0)/360
        wind[NAMES[k]]=dict(positive_axis_passages=wraps[j],initial_degrees=[l0,u0],
           final_degrees=[l1,u1],turns=[down(low,10**9),up(high,10**9)])
    def relative_floor(key):
        x,y=wind['Neptune'][key];u,v=wind['Pluto'][key]
        check(x>v or y<u,'unresolved endpoint alignment')
        return 0 if x>v else -1
    expected=wraps[0]-wraps[1]+relative_floor('final_degrees')-relative_floor('initial_degrees')
    check(expected==len(conj),'conjunction count and winding numbers disagree')
    inside=dict(empty=True)
    if inner[0]:
        angular=angle_lower(R(inner[1],UNIT))-up(half*w*180/PI_LO,1000)
        bmin=R(inner[2],UNIT)-half*p['vertical']
        zmin=R(inner[3],UNIT)-half*(p['vertical']+n['vertical'])
        inside=dict(candidate_samples=inner[0],absolute_longitude_difference_lower_deg=max(0,angular),
                    pluto_z_lower_AU=down(length*bmin),pluto_minus_neptune_z_lower_AU=down(length*zmin))
    events=dict(stride_years=stride,conjunction_years=conj,radial_years=cross,
                extra_pairs=extra,uncertain=unknown)
    data=(json.dumps(events,indent=2)+'\n').encode()
    if witness:Path(witness).write_bytes(data)
    return dict(model=r['model'],files=r['files'],years=r['years'],
        events_sha256=hashlib.sha256(data).hexdigest(),
        projected_conjunctions=len(conj),projected_conjunctions_first=conj[:5],projected_winding=wind,
        radial_sign_changes=len(cross),radial_extra_pairs=len(extra),
        radial_order_reversals_at_least=len(cross)+2*len(extra),radial_count_exact=not unknown,
        radial_unresolved_intervals=unknown,
        angular_sector_degrees=sector,when_pluto_inside_neptune=inside,
        sample_stride_years=stride,relative_angular_drift_max_rad=up(width*w),
        half_stride_radial_change_max_AU=up(length*half*v),
        radial_interpolation_error_AU=up(length*width**2/8*dv),rates_scaled=dict(neptune=n,pluto=p))

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--exact',action='store_true');a.add_argument('--witness',type=Path)
    opt=a.parse_args()
    res=geometry(opt.paths,opt.prefix,opt.witness)
    print(json.dumps(res if opt.exact else to_float(res),default=str,indent=2))
