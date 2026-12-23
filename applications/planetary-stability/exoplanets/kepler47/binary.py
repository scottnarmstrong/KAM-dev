"""Spatial Newtonian five-body model of the Kepler-47 Table 7 solution."""
from fractions import Fraction as R
from pathlib import Path
import hashlib, json, math, sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
TABLE = HERE/'table7.txt'
SOURCE = 'https://arxiv.org/pdf/1904.07255#page=53'
NAMES = ['A','B','b','d','c']
EPOCH = '2454965.000'
GAUSS = R('0.01720209895')
YEAR = R(1461,4)
STEPS = 1024
LENGTH = R(1,4)
TIME = YEAR*4/STEPS
K = 24
MAGIC = 0x313734504B

def check(ok,why):
    if not ok:
        raise ArithmeticError(why)

def rows():
    raw = [s.split() for s in TABLE.read_text().splitlines() if s and not s.startswith('#')]
    check([x[0] for x in raw] == 'mass x y z vx vy vz'.split(), 'order')
    check(all(len(x)==6 for x in raw), 'count')
    return [[R(x) for x in r[1:]] for r in raw]

data = rows()
mass = data[0]
GM = [GAUSS**2*x for x in mass]
M = [x*TIME**2/LENGTH**3 for x in GM]
alpha = mass[1]/(mass[0]+mass[1])

def vectors(j):
    # Right-handed, with X,Y in the original x,z plane.
    return [[data[j][i],data[j+2][i],-data[j+1][i]] for i in range(5)]

def relative(u,s):
    return [[(x-y)*s for x,y in zip(b,u[0])] for b in u[1:]]

Q = relative(vectors(1),1/LENGTH)
V = relative(vectors(4),TIME/LENGTH)
state = sum(Q+V,[])

def desc():
    return dict(model='K47-T7',bodies=NAMES,epoch_BJD=EPOCH,table=SOURCE,
                sha256=hashlib.sha256(TABLE.read_bytes()).hexdigest(),
                gaussian=str(GAUSS),rotation=['x','z','-y'],origin='A',
                unit_length_AU=str(LENGTH),unit_time_day=str(TIME),
                mu=list(map(str,M)),q=[list(map(str,q)) for q in Q],
                v=[list(map(str,v)) for v in V])

def elements():
    """Independent scale and coordinate check against Table 8 in Jacobi coordinates."""
    pos,vel=vectors(1),vectors(4)
    for i in range(1,5):
        def difference(b):
            return [x-sum(GM[j]*b[j][k] for j in range(i))/sum(GM[:i])
                    for k,x in enumerate(b[i])]
        u,v=difference(pos),difference(vel)
        mu=sum(GM[:i+1])
        un=math.sqrt(sum(x*x for x in u))
        vsq=sum(x*x for x in v)
        a=1/(2/un-float(vsq/mu))
        h=[u[(j+1)%3]*v[(j+2)%3]-u[(j+2)%3]*v[(j+1)%3] for j in range(3)]
        hsq=sum(x*x for x in h)
        e=math.sqrt(1-float(hsq/mu)/a)
        inc=math.degrees(math.acos(float(h[1])/math.sqrt(hsq)))
        yield dict(body=NAMES[i],a=a,e=e,i=inc,period_days=2*math.pi*math.sqrt(a**3/float(mu)))

if __name__=='__main__':
    print(json.dumps(list(elements()),indent=2))
    print('kappa and mass ratio',float(M[0]),float(sum(M[1:])/M[0]))
    for row in (vectors(1),vectors(4)):
        print('COM',*[float(sum(m*x for m,x in zip(mass,z))/sum(mass)) for z in zip(*row)])
