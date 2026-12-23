"""Rational bounds for the K47-T7 experiment. See ../../notes/validation.pdf."""
from binary import *
from functools import lru_cache

N,P,DG=12,66,36
def b(e): return R(2)**e
U,W,H,G=b(-160),b(-96),R(1,4),R(3,4)
ETA=R('.36')
KM=R('.04')
SLO=[R('.093')]*4+[R('.264')]*6
GRID=b(-50)
OBS=R('1e-14')
TAIL_MAX=tuple([-132,-128,-128,-69,-69,-77,-69]*2+
               [-132,-119,-119,-60,-60,-68,-60]*2+[-65,3,6])
def up(x,d=10**62): return R(math.ceil(x*d),d)
def down(x,d=10**62): return R(math.floor(x*d),d)
def lower_root(x,d=10**16):
    check(x>=0,'square root')
    return R(math.isqrt(math.floor(x*d*d)),d)
def upper_root(x,d=10**16):
    return lower_root(x,d)+R(1,d)

@lru_cache(None)
def ranges():
    sys.path.insert(0,str(BASE/'validate'))
    import guards
    # Inherit the larger N=27, K=54 integer range tests. The original
    # elements routine is absent here and its bounds are unused.
    guards.ranges()
    check(N<=guards.N and K<=guards.K and P==guards.P and DG==guards.M,'integer ranges')
    check(0<M[0]<KM and all(0<x<1 for x in M),'gravity')
    check(sum(M[1:])/M[0]+4*(U+W)<ETA,'total mass ratio')
    check(upper_root(8192*R(7,4)+R('1e-32'))<128,'nominal displacement')
    check(b(-160)*8<OBS and 16*GRID>=OBS,'tube injection')
    check(0<alpha<1 and all(1/(M[0]+M[1]+x)<32 for x in (0,*M[2:])),'tube constants')
    # Fixed-point path coefficient before narrowing, and the short products.
    check(max(64,8*(P+2))*2**50<2**61,'tube path coefficient')
    check(2**61*2**61<2**127 and 4*2**61<=2**63,'tube products')
    check((R('.3')+R('.002'))**2<R('.092') and
          (R('.5')+R('.004'))**2<R('.263'),'tube geometry')
    check(R(1,32)**3*64>KM**2,'initial inverse cube')
    L=R(7,2)*KM*((1+ETA)/R('.3')**3+2*ETA/R('.5')**3)
    Q2=9*KM*((1+ETA)/R('.3')**4+4*ETA/R('.5')**4)
    check(L<=8 and Q2<=80,'force derivative and Taylor bounds')
    check(2*KM/R('.3')**3<64 and KM/R('.3')**2<5,'assembly')
    return L,Q2

@lru_cache(1024)
def defects(tails):
    ranges()
    check(len(tails)==31 and all(isinstance(t,int) and -500<=t<=u
          for t,u in zip(tails,TAIL_MAX)),'tail guards')
    Psum=sum((n+3)*U for n in range(P+1))
    rad=sum((b(-136)/n+10*U+(2+R(1,n))*(n+3)*U) for n in range(1,P+1))
    z=b(-142)+(8192+1)*5*U
    w0=16*z+300*U
    def inner(a):
        return sum((n+2+(n+1)*a)*W for n in range(DG+1))
    def edge(t,s,r):
        ts,tw,tg,tr,td,th,tj=(b(max(tails[i+t],tails[i+t+7])) for i in range(7))
        es=3*(Psum+ts)
        check(es<R('1e-32') and r**2<s,'distance')
        Z=rad+3*tw
        ew=8*w0+R('1.5')*Z/s+R('.06')*es/(s*s*r)
        eg=128*8*w0+R('1.6')*Z/r+R('.07')*es/(s*s)+Psum+tg
        er=(DG+1)*(b(-80)+3*W)+inner(512)+tr+td
        eh=inner(512)+th
        ej=ew+td+(DG+1)*W+3*(inner(256)+tj+128*eh+er+512*(DG+1)*es+ew)
        return eg,ej
    gs,js=edge(0,R('.092'),R('.3'))
    gp,jp=edge(14,R('.263'),R('.5'))
    E=(1+ETA)*gs+ETA*gp+7*(5*(P+1)+5)*U+(P+1)*b(-140)
    A=(1+ETA)*js+ETA*jp+7*(2*(DG+1)*W+64*(U+W))
    mid=2*b(-78)+2*b(-89)+b(-92)
    D0=K*((DG+1)*b(-79)+N*(R((DG+1)*(DG+2),2)*mid+b(tails[28])))
    D=D0+8*K*N*A
    check(E<=R('1e-4'),'small acceleration defect')
    return up(E),up(D)

def norms(B,C,e):
    check(0<B<=64*2**48 and 0<C<=2**61 and 0<=e<=2**42,'norm fields')
    p=C*b(-29)
    delta=(e+1)*b(-48)+K*p*b(-57)
    check(delta<1,'inverse defect')
    return (B+1)*b(-48),up(p/(1-delta),10**12),delta

def compare(B,C,E,D,years,rho,cap):
    check(B>0 and C>0 and 0<E<R('1e-4') and D>0 and cap>0 and years>0 and rho>=0,'comparison')
    p=((1+H)*B*cap+8*H*U+H**2*E/2)/G
    v=B*cap+8*U+H*(8*p+E)
    check(max(p,v)<=OBS,'observable tube')
    t=years*STEPS*H
    grow=t*C/G*(E+64*U+(D+64*K*W)*cap+80*p**2)
    need=C*(rho+U)+grow
    check(need<=cap,'moving frame comparison fails')
    return dict(radius=rho,cap=cap,initial=C*(rho+U),increase=grow,
                fraction_used=need/cap,position=p,velocity=v)

def choose(B,C,E,D,years,rho=None):
    """Choose simple decimal inputs. Accept only by exact comparison."""
    t=years*STEPS*H
    pi=(1+H)*B/G
    p0=(8*H*U+H**2*E/2)/G
    a=t*C/G*80*pi**2
    l=t*C/G*(D+64*K*W+160*pi*p0)
    check(l<1,'tangent growth')
    rmax=min((1-l)/(2*a),OBS/(6*B))
    c=t*C/G*(E+64*U+80*p0**2)+C*U
    allowed=(rmax*(1-l-a*rmax)-c)/C
    check(allowed>0,'nominal comparison')
    if rho is None:
        rho=R(10)**math.floor(math.log10(float(allowed)*.8))
    # Pick a tight upper bound by monotone bisection. The final test
    # alone is sufficient, including when a requested radius is too large.
    low=R(0);high=rmax
    for _ in range(104):
        x=(low+high)/2
        if x*(1-l-a*x)>=c+C*rho:high=x
        else:low=x
    cert=compare(B,C,E,D,years,rho,up(high*R('1.001')))
    return dict(**cert,sufficient_max=down(allowed))

def display(a):
    if isinstance(a,R):return float(a)
    if isinstance(a,dict):return {k:display(v) for k,v in a.items()}
    if isinstance(a,(list,tuple)):return [display(x) for x in a]
    return a
