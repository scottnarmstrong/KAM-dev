"""Fixed model SS9-1969. No barycenter uncertainty or relativistic terms."""
from pathlib import Path
from fractions import Fraction as R
import json, hashlib, math
BASE=Path(__file__).resolve().parents[1]
# DE440 in km^3 / s^2 from https://ssd.jpl.nasa.gov/astro_par.html
AU=R('149597870.7')
YEAR=R('365.25')*86400
GM=list(map(R,['132712440041.279419','22031.868551','324858.592000',
     R('398600.435507')+R('4902.800118'),'42828.375816','126712764.100000',
    '37940584.841800','5794556.400000','6836527.100580','975.5']))
M=[g*YEAR**2/AU**3 for g in GM]
NAMES=['Sun','Mercury','Venus','Earth-Moon','Mars','Jupiter','Saturn','Uranus','Neptune','Pluto']
JD=R('2440400.5')
def initial(j):
    f=BASE/f'inputs/vector{j}.json'
    d=json.loads(f.read_text())['result']
    target=(199 if j==1 else 299 if j==2 else j)
    for k in (NAMES[j]+f' Barycenter ({target})','Sun (10)','DE441','GEOMETRIC cartesian states','AU-D','Ecliptic of J2000.0','TDB'):
        if k not in d: raise ValueError(f'Bad Horizons input {j}, missing {k}')
    v=d.split('$$SOE')[1].split('$$EOE')[0].strip().rstrip(',').split(',')
    if len(v)!=8 or R(v[0])!=JD: raise ValueError('epoch')
    return [R(z) for z in v[2:5]],[R(z)*R('365.25') for z in v[5:]]
Q,V=map(list,zip(*(initial(j) for j in range(1,10))))
def arrays():
    import numpy as np
    return np.array(M,float),np.array(Q,float),np.array(V,float)
def manifest():
    return dict(model='SS9-1969',bodies=NAMES,jd_tdb=str(JD),units='AU and Julian year',origin='Sun',axes='J2000 ecliptic',mu=list(map(str,M)),
      q=[list(map(str,q)) for q in Q], v=[list(map(str,v)) for v in V],
      source='https://ssd.jpl.nasa.gov/astro_par.html', inputs={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted((BASE/'inputs').glob('vector?.json'))})
if __name__=='__main__':
    print(json.dumps(manifest(),indent=2))
