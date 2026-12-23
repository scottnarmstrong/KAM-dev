"""Verify uniform frame bounds and the scalar inequalities for a spatial box.

This calculation follows the proof in notes/confinement.tex. The central
orbit and moving basis are from frame.py. All comparisons after the
frame and spectral tests are rational.
"""
from frame import (A,check,constants,floquet,R,YEAR,LENGTH,PERIOD,HERE,digest,ARCHIVE,DIR,SCALES)
import argparse,json,math

def spectrum(diagonal):
    d=diagonal[0]+diagonal[1]
    check(len(d)==24 and all(z==1 for z in d[:4]),'neutral and rotating columns')
    count=0
    for i in range(4,24):
        for j in range(24):
            for k in range(j,24):
                if j<4 and k==i:continue
                check((d[j]*d[k]-d[i]).abs_lower()>A(1)/100,'quadratic divisor')
                count+=1
    check(count==20*(300-4),'all quadratic divisors')
    return count

def basis():
    B,C,I,L,u,v=constants()
    check(SCALES==[500,150,2,8,800,90,54,39,105,66,3,5,9,7],'scales')
    check(I<1 and max(B)<2303 and max(C)<A('1.274'),'midpoint frame bounds')
    check(L<A('0.13') and u<65 and v<11,'shear')
    c=(A('3.13')/16).exp()
    check(2303*c<2810 and A('1.274')*c<A('1.56'),'panel propagation')
    n=spectrum(floquet()[2])
    return dict(panels=600,checked_divisors=n,interval_midpoint_norm=2303,
       midpoint_inverse=R('1.274'),epoch_inverse=1,shear=R('0.13'),
       domain_B=2810,domain_C=R('1.56'),clock=65,rotation=11,min_divisor=R('0.01'),
       panels_sha256=digest(DIR/'panels.sha256'),center_sha256=digest(DIR/'focus/center.json'))

def field():
    tube=R('1e-5')
    rs,rp=R('0.383'),R('0.322')
    check(R('13.8')/36-2*tube>rs and R('11.62')/36-4*tube>rp,'separations')
    eta=R('0.02')
    def edge(p):return R(1,25)*((1+eta)*rs**(-p-2)+2**p*eta*rp**(-p-2))
    check(R('3.5')*edge(1)<3,'linear force')
    check(9*edge(2)<20,'quadratic force')
    check(16*edge(2)<36,'absolute coefficient sums')
    check(177*edge(3)<1300,'cubic force')
    return dict(tube=tube,rs=rs,rp=rp,L=3,Q=20,Qsum=36,R3=1300)

def scalar():
    m=field()
    B,C,L,Q=2810,R('1.56'),m['L'],m['Q']
    U,V=100,50
    r=R('1e-11')
    check(B*r<m['tube'],'bootstrap tube')
    contraction=500*C*((L+1)*B+Q*B**2*r)*r
    check(contraction<R('0.01'),'modulation contraction')
    K=math.ceil(C*((1+U*r)*Q*B*B+(L*U+V)*B))
    check(65+500*K*r<U and 11+150*K*r<V,'time and rotation speeds')
    K3=math.ceil(C*(m['R3']*B**3+U*Q*B**2+(500*L+150)*K*B))
    P=math.ceil(C*(m['Qsum']*B**2+(65*L+11)*B))
    H=PERIOD*100*P
    G=K3+(2*K+P)*H
    energy=36*B**2
    return dict(field=m,cap=r,U=U,V=V,contraction=contraction,
       B=B,C=C,K=K,K3=K3,P=P,H=H,G=G,level=energy)

def enclosure(s,rho,years,cap):
    # The center is the explicit dyadic state with zero vertical components.
    # Both directions use the same test. A strict bootstrap suffices.
    r0=rho+R('1e-50')
    b=cap
    check(0<rho and r0<b<=s['cap'] and years>0,'positive radii and time')
    dt=R(years)/(YEAR*(1-s['U']*b))
    delta=b*b+r0*r0
    level=r0+s['level']*delta
    mode=r0+s['H']*delta+s['G']*dt*b**3
    check(max(level,mode)<b,'transformed amplitude bootstrap')
    y=s['B']*b
    return dict(radius=rho,years_each_direction=years,modal_cap=b,duration=dt,
       level_bound=level,mode_bound=mode,position_component_AU=LENGTH*y,
       speed_component_AU_per_year=LENGTH*y/YEAR,
       minimum_planet_AU=R('11.62')-4*LENGTH*y,minimum_solar_AU=R('13.8')-2*LENGTH*y,
       initial_position_AU=LENGTH*rho,initial_speed_AU_per_year=LENGTH*rho/YEAR,
       clock_drift_years=dt*YEAR*s['U']*b,rotation_drift_rad=dt*s['V']*b)

def conclusions():
    s=scalar()
    runs=[enclosure(s,R(10)**(-k),10**(2*k-22),2*R(10)**(-k)) for k in range(14,19)]
    return dict(inequalities=s,boxes=runs)

def display(a):
    if isinstance(a,list):return [display(q) for q in a]
    if isinstance(a,dict):return {k:display(v) for k,v in a.items()}
    if type(a)==R:return float(a)
    return a
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--scalar',action='store_true',help='only recheck the rational inequalities')
    a.add_argument('--out',type=type(HERE))
    args=a.parse_args()
    v=conclusions()
    if not args.scalar:
        v['bounds']=basis()
        reference=json.loads((HERE/'basic.json').read_text())
        # The original index included an unrelated collection of twist
        # computations. Compare every field apart from the two index digests.
        del reference['bounds']['archive_sha256']
        fresh=json.loads(json.dumps(v,default=str))
        del fresh['bounds']['panels_sha256']
        check(fresh==reference,'comparison with the historical calculation')
    if args.out:
        check(not args.scalar,'all tests required for export')
        with args.out.open('x') as out:json.dump(v,out,indent=2,default=str);out.write('\n')
    print(json.dumps(display(v),indent=2))
