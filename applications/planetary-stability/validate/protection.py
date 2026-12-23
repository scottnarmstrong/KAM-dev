"""A phase-protection inequality independent of the distance and event tests.

The four intervals refer to Pluto's absolute eccentric anomaly, in radians.
All constants are exact. See notes/protection.tex for the angular reduction.
"""
from fractions import Fraction as R
import json
from majorants import check,to_float
from report import down,up
from resonance import PI_LO

def powers(x):
    return (x-x**3/6+x**5/120-x**7/5040,
            1-x**2/2+x**4/24-x**6/720+x**8/40320)
def projection(c):return (1-c)/(2*c)   # tan of the error, using a lower bound on cosine
def theorem():
    # Dimensionful quantities in AU. All other constants in radians.
    a,b=R('.2'),R('.29')
    q=R('.027')
    cP,cN=R('.945'),R('.9985')
    check(1-(19*R(22,7)/180)**2/2>R('.944') and
          powers_for_cos(19*R(22,7)/180)>=cP and 1-(3*R(22,7)/180)**2/2>=cN,
          'inclination bounds')
    check(cP*cN>=R('.94'),'product of projection cosines')
    check(R('29.8')*(1-q)>=R('28.99') and R('30.4')*(1+q)<=R('31.23'),'Neptune radius')
    # beta=e/(1+sqrt(1-e^2)). Thus .10 <= beta_P <= .15, beta_N <= .01351.
    check(a/2>=R('.10') and 1-b*b>=R('.95')**2 and b/R('1.95')<=R('.15'),'Pluto beta')
    check(1-q*q>=R('.999')**2 and q/R('1.999')<=R('.01351'),'Neptune beta')
    ratio=R(15,85)
    check(3*a+4*R(1,11)*(1-ratio**2/3)>R('.95') and
          3*b+4*ratio<R('1.58'),'eccentric anomaly correction')
    delta=q+2*R(1351,98649)+projection(cN)+projection(cP)
    check(delta<=R('.09'),'longitude corrections')
    # [0,1.5], [1.5,1.7], [1.7,1.9], [1.9,pi]
    rows=[]
    for lo,hi,r,x in [('0','1.5','27.5','.39'),('1.5','1.7','38','.30'),
                      ('1.7','1.9','39.79','.179'),('1.9',None,'41.3','0')]:
        lo,r,x=map(R,(lo,r,x))
        cos=powers(lo)[1]
        check(R('38.8')*(1-cos*(b if cos>=0 else a))>=r,'Pluto radius')
        f=None
        if hi is not None:
            hi=R(hi)
            f=max(R('.58'),hi-R('.95')*powers(hi)[0])
            check(R('1.54')-2*R('.09')-f>=2*x,'angular margin')
        d2=max(R(0),r-R('31.23'))**2+r*R('28.99')*R('.94')*x*x*(1-x*x/12)
        check(d2>100,'ten AU separation')
        rows.append(dict(anomaly_rad=[lo,hi],F_max=f,projected_gap_rad=x,
                         pluto_radius_AU=r,distance_squared_lower_AU2=down(d2)))
    return dict(angle_min_rad=R('1.54'),angle_min_deg_sufficient=up(R('1.54')*180/PI_LO,1000),
                other_correction_max_rad=up(delta),regions=rows,strict_separation_AU=10)

def powers_for_cos(x):
    return 1-x**2/2+x**4/24-x**6/720

def apply(orbits,angles):
    n,p=orbits['Neptune'],orbits['Pluto']
    low,high=angles
    a=theorem()
    tests=dict(axis_N=n['a_AU'][0]>=R('29.8') and n['a_AU'][1]<=R('30.4'),
        axis_P=p['a_AU'][0]>=R('38.8'),ecc_N=n['e'][1]<=R('.027'),
        ecc_P=p['e'][0]>=R('.2') and p['e'][1]<=R('.29'),
        inclination_N=n['i_degrees_max']<=3,inclination_P=p['i_degrees_max']<=19,
        resonance_sector=min(low,360-high)*PI_LO>=180*a['angle_min_rad'])
    return dict(conditions=tests,all_pass=all(tests.values()),angle_deg=angles,inequality=a)

if __name__=='__main__':print(json.dumps(to_float(theorem()),indent=2))
