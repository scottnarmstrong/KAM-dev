"""Finite-time 3:2 resonance and radial ordering for Pluto and Neptune.

The requested main report must succeed. Enclose annual observables on the
recorded states, then control their variation between consecutive years.
No trigonometric library is used to accept a sector or an oscillation.
"""
import argparse,json,math,hashlib
from pathlib import Path
from fractions import Fraction as R
from annual import records, coords
from interval import I,UNIT,dot,norm,cross,product,conj,exp_i
from report import MASS,NAMES,check,to_float,down,up,sqrtlo,sqrthi,report

G = [(MASS[0]+m)/1024 for m in MASS]
GI = list(map(I.of,G))
HALF_YEAR = 16   # scaled time
def orbit(row,i):
    q,v = coords(row,i)
    g = GI[i]
    r = norm(q)
    h = cross(q,v)
    hnorm = norm(h)
    nh = [x/hnorm for x in h]
    check(nh[2].lo>0,'retrograde')
    def flat(v):
        k=v[2]/(1+nh[2])
        return v[0]-k*nh[0],v[1]-k*nh[1]
    alpha = 2/r - dot(v,v)/g
    evec = [x/g - y/r for x,y in zip(cross(v,h),q)]
    e = norm(evec)
    b = (1-e.sq()).sqrt()
    u = dot(q,v)*(alpha/g).sqrt()
    ec,zc = flat(evec),flat(q)
    k = u/(1+b)
    ef = zc[0]*alpha+ec[0]-k*ec[1],zc[1]*alpha+ec[1]+k*ec[0]
    lam = product(ef,exp_i(-u))
    # These intervals represent complex unit vectors, even when e_N=0.
    check((lam[0].sq()+lam[1].sq()).lo<=UNIT<=(lam[0].sq()+lam[1].sq()).hi,'longitude identity')
    data = dict(r=r,a=1/alpha,e=e,lon=lam)
    if i==9:
        sini=(nh[0].sq()+nh[1].sq()).sqrt()
        node = -nh[1]/sini,nh[0]/sini
        peri = ec[0]/e,ec[1]/e
        om = product(peri,conj(node))
        check(om[1].lo>0,'argument outside (0,pi)')
        data.update(sini=sini,peri=peri,omega=om)
    return data

def observables(row):
    n,p=orbit(row,8),orbit(row,9)
    z = product(p['lon'],conj(n['lon']))
    phi = product(product(z,z),product(p['lon'],conj(p['peri'])))
    norm2=phi[0].sq()+phi[1].sq()
    check(norm2.lo<=UNIT<=norm2.hi,'resonant angle identity')
    return dict(cos_phi=phi[0],sin_phi=phi[1],cos_omega=p['omega'][0],sin_i=p['sini'],
                radius_difference=p['r']-n['r'],pluto_axis=p['a'])

def rate(table,i):
    """Bounds on derivatives per unit of scaled time, in radians."""
    t=table[NAMES[i]]
    g=G[i];P=t['perturbation']
    l,r=t['r_AU'];em,e=t['e'];ami,ama=t['a_AU']
    v=sqrthi(g*(2/l-1/ama))
    h=sqrtlo(g*ami*(1-e*e))
    b=sqrtlo(1-e*e)
    check(h>0 and b>0 and t['sin_i_max']<R(1,2),'angle domains')
    dh=r*P/h                     # rate of normalized angular momentum
    de=2*r*v*P/g
    da=2*v*P/g                   # rate of inverse semimajor axis
    du=r*P*sqrthi(1/(ami*g))+e*da*ama/2
    db=e*de/b
    dec=R(3,2)*de+2*dh*e
    dq=2*r*dh
    df=r*da+dq/ami+dec+(dec*e+e*du)/(1+b)+e*e*db/(1+b)**2
    # A second, sharper estimate uses the cancellation in the Gauss
    # equation for the osculating mean anomaly. Both rates are given.
    si=t['sin_i_max']
    tilt=dh*si/(1+sqrtlo(1-si*si))
    radial=2*r*P*sqrthi(1/(g*ami))
    gauss=radial+e*de/(1+b)+tilt
    if i==9:
        check(em>0 and b>R(2,3),'Pluto perihelion')
        # 3 lambda - varpi = 3M + 2 varpi. The coefficient of the
        # in-plane perihelion rate is 2-3*sqrt(1-e^2), of modulus <= 1.
        pluto=3*radial+de/em+2*tilt
    else:pluto=R(0)
    return dict(low=sqrtlo(g/ama**3),high=sqrthi(g/ami**3),
                dl=up(gauss,10**18),pluto=up(pluto,10**18),dh=up(dh,10**18),
                dp=up(de/em+tilt,10**18) if i==9 else R(0),
                elementary_dl=up(df+du,10**18),elementary_dp=up(dec/em,10**18) if i==9 else R(0))

def pi_enclosure():
    # Machin's identity with alternating sums. Verify both decimal bounds used below.
    def atan(k):
        a=sum(R((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(16))
        return a,a+R(1,33*k**33)
    a,b=atan(5);c,d=atan(239)
    l,r=R('3.141592653589793'),R('3.141592653589794')
    check(l<16*a-4*d<16*b-4*c<r,'pi enclosure')
    return l,r
PI_LO,PI_HI=pi_enclosure()
def angle_lower(c):
    """Lower bound for arccos(c) in degrees on a .001 degree grid."""
    if c>=1: return R(0)
    check(c>=-1,'cosine range')
    lo,hi=0,180000
    while hi-lo>1:
        mid=(lo+hi)//2
        x=PI_HI*mid/180000
        # Here x<pi. Taylor's inequality for cos about zero.
        b=sum((-1)**j*x**(2*j)/math.factorial(2*j) for j in range(13))-x**25/math.factorial(25)
        if b>=c:lo=mid
        else:hi=mid
    return R(lo,1000)

def change_sign(history,z,gap=0):
    year,x = z
    sign=1 if x.lo>gap else -1 if x.hi < -gap else 0
    if sign and (not history or sign!=history[-1][1]):
        history.append([year,sign])

def audit(paths, prefix=False, save_witness=None, **options):
    r=report(paths,prefix,**options)
    return audit_samples(r,records(paths,r['files'],save=True),save_witness)

def audit_samples(r,samples,save_witness=None,*,stride=1,half_step=HALF_YEAR,length=1,observer=None):
    """Uniform sample grid in years. Rates and coordinates use the model units."""
    check(stride>0 and half_step>0 and length>0,'resonance sample units')
    check(r['comparison']['vertex']<=R('1e-15'),'annual slack')
    n=rate(r['orbits'],8);p=rate(r['orbits'],9)
    kepler=max(3*p['high']-2*n['low'],2*n['high']-3*p['low'])
    dphi=kepler+p['pluto']+2*n['dl']
    elementary=kepler+3*p['elementary_dl']+2*n['elementary_dl']+p['elementary_dp']
    init=None;low={};high={};cross=[];swings=[];axis_witness=None
    upper_side=lower_side=None
    for number,row in enumerate(samples):
        year=row[0]
        check(year==stride*number,'nonuniform observation times')
        z=observables(row)
        if observer is not None:observer(row,z)
        c=z['cos_phi'].hi
        if z['sin_phi'].hi>=0 and (upper_side is None or c>upper_side):upper_side=c
        if z['sin_phi'].lo<=0 and (lower_side is None or c>lower_side):lower_side=c
        for k,x in z.items():
            if k not in low or x.lo<low[k][1].lo:low[k]=(year,x)
            if k not in high or x.hi>high[k][1].hi:high[k]=(year,x)
        change_sign(cross,(year,z['radius_difference']))
        # |sin(phi)| > 7/8 > sqrt(3)/2 exhibits excursions > 60 degrees
        # from pi, on alternating sides of pi. No counting of tiny recrossings.
        change_sign(swings,(year,z['sin_phi']),UNIT*7//8)
        if init is None:init=z['pluto_axis']
        if not axis_witness and 100*z['pluto_axis'].hi < 99*init.lo:
            axis_witness=(year,z['pluto_axis'])
    check(year==r['years'],'annual end')
    sinmin=low['sin_i'][1].lower-half_step*p['dh']
    check(sinmin>0,'node singularity')
    dom=p['dp']+p['dh']/sinmin
    d1=up(half_step*dphi*180/PI_LO,1000)
    d2=up(half_step*dom*180/PI_LO,1000)
    annual_min=angle_lower(high['cos_phi'][1].upper)
    annual_om_min=angle_lower(high['cos_omega'][1].upper)
    annual_om_max=180-angle_lower(-low['cos_omega'][1].lower)
    m=annual_min-d1
    left=angle_lower(R(upper_side,UNIT)) if upper_side is not None else R(180)
    right=angle_lower(R(lower_side,UNIT)) if lower_side is not None else R(180)
    check(min(left,right)==annual_min,'resonant sector signs')
    m0=annual_min-up(half_step*elementary*180/PI_LO,1000)
    check(m>0 and annual_om_min>d2 and annual_om_max+d2<180,'sector not proved')
    def witness(x,scale=length):
        if x is None:return None
        return [x[0],down(scale*x[1].lower,10**10),up(scale*x[1].upper,10**10)]
    proof=dict(radial_signs=cross,large_swings=swings)
    data=(json.dumps(proof,indent=2)+'\n').encode()
    if save_witness:Path(save_witness).write_bytes(data)
    return dict(model=r['model'],files=r['files'],years=r['years'],records=number+1,
        crossing_signs_sha256=hashlib.sha256(data).hexdigest(),
        pluto_axis_initial=witness((0,init)),first_annual_drop_over_one_percent=witness(axis_witness),
        radial_difference_annual_AU=[witness(low['radius_difference']),witness(high['radius_difference'])],
        radial_order_reversals_at_least=len(cross)-1,first_radial_signs=cross[:5],
        neptune_pluto_distance_AU=r['distances_AU']['Neptune / Pluto'],
        continuous_phi_deg=[left-d1,360-right+d1],symmetric_phi_deg=[m,360-m],
        elementary_phi_deg=[m0,360-m0],continuous_omega_deg=[annual_om_min-d2,annual_om_max+d2],
        continuous_sin_i_min=down(sinmin),large_excursions=swings,
        crossings_of_180_deg_at_least=max(0,len(swings)-1),
        full_back_and_forth_swings_at_least=max(0,(len(swings)-1)//2),
        half_year_drift_deg=dict(phi=d1,omega=d2),annual_arccos_min_deg=annual_min,
        annual_omega_deg=[annual_om_min,annual_om_max],annual_max_cos_phi=witness(high['cos_phi'],1),
        rates_scaled=dict(neptune=n,pluto=p,phi=dphi,omega=dom))

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('paths',type=Path,nargs='+')
    a.add_argument('--prefix',action='store_true'); a.add_argument('--exact',action='store_true')
    a.add_argument('--witness',type=Path)
    a.add_argument('--rho',type=R,default=R('1e-27'))
    a.add_argument('--cap',type=R,default=R('2e-19'))
    opt=a.parse_args()
    check(opt.rho>=0 and opt.cap>0,'radius')
    r=audit(opt.paths,opt.prefix,save_witness=opt.witness,rho=opt.rho,cap=opt.cap)
    print(json.dumps(r if opt.exact else to_float(r),indent=2,default=str))
