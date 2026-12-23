"""Exact rational constants for positive-time SS9 validation.
All values displayed in decimal are for reading only. No acceptance
decision uses floating point. See notes/error.md for the inequalities."""
from fractions import Fraction as R
import math
P=66
M=36
N=27
K=54
H=R(1,4)
def b(k):return R(2)**k
U,V=b(-160),b(-96)
CM=R('0.0014')
def check(t,why):
    if not t: raise ArithmeticError(why)
def eq(x): return float(x)
def upper(x,k=10**54):return R(math.ceil(x*k),k)
def prove(tails=None, threshold=13):
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
    from model import M as MASS
    check(R(1,27)<MASS[0]/1024 and sum(MASS)/1024<R(1,25),'gravity range')
    check(sum(MASS[1:])/MASS[0]+9*V<CM,'mass ratio')
    km=R('.04')
    check(type(threshold) is int and 0<=threshold<=13,'mixed product threshold')
    caps=[-132,-128,-128,-69,-69,-77,-69]*2+[-132,-119,-119,-60,-60,-68,-60]*2+[-65,3,6]
    if tails is None: tails=caps
    check(len(tails)==31 and all(type(x) is int and -500<=x<=cap
            for x,cap in zip(tails,caps)),'reported tail limits')
    def edge(star):
        floor=R('.075' if star else '.015')
        radius=R('.27' if star else '.12')
        # Combine the two groups for each type of displacement.
        i=0 if star else 14
        ts,tw,tg,tr,twd,th,tj=[b(max(tails[i+k],tails[i+k+7])) for k in range(7)]
        prod=sum((n+3)*U for n in range(P+1))
        es=3*(prod+ts)
        check(es<R('.000001') and radius**2<floor,'edge distance')
        # Residual of the scalar weight equation, integrated over [0,1].
        rs=sum((b(-136)/n+10*U+(2+R(1,n))*(n+3)*U) for n in range(1,P+1))+3*tw
        z=b(-142)+(8192+1)*5*U
        ew0=16*z+300*U
        ew=8*ew0+R('1.5')*rs/floor+R('.06')*es/(floor**2*radius)
        eg=128*8*ew0+R('1.6')*rs/radius+R('.07')*es/floor**2+prod+tg
        # R, H and J are the three successive tidal polynomials.
        def ip(d):
            return sum((n+2+(n+1)*d)*V for n in range(M+1))
        er=(M+1)*(b(-80)+3*V)+ip(512)+tr+twd
        eh=ip(512)+th
        ej0=ip(256)+tj
        ej=ew+twd+(M+1)*V+3*(ej0+128*eh+er+512*(M+1)*es+ew)
        return dict(s=es,radial=rs,w0=ew0,w=ew,g=eg,r=er,h=eh,j=ej)
    st=edge(True);pl=edge(False)
    E=(1+CM)*st['g']+CM*pl['g']+17*(5*(P+1)+5)*U+(P+1)*b(-140)
    A=(1+CM)*st['j']+CM*pl['j']+17*((M+1)*2*V+64*(U+V))
    # IFMA products in transport.hpp including switches to zero
    pw=2*b(threshold-91)+2*b(-89)+b(-92)
    D=K*((M+1)*b(-79)+N*(R((M+1)*(M+2),2)*pw+b(-65)+8*A))
    RS,RP=R('.27'),R('.12')
    check((RS+R('.002'))**2<R('.075') and (RP+R('.004'))**2<R('.0159'),'tube radii')
    L=R('3.5')*km*((1+CM)/RS**3+2*CM/RP**3)
    Q=9*km*((1+CM)/RS**4+4*CM/RP**4)
    check(L<=8 and Q<=80,'force bounds')
    check(2*km/RP**3<64 and km/RP**2<5,'exact radial force caps')
    check(E<=EB and D<=DB,'polynomial error allowance')
    if tails==caps and threshold==13:
        return dict(star=st,pair=pl,E=E,D=D,A=A,L=L,Q=Q)
    # This alternative uses the measured tails and the infinity operator norm.
    # Row of one 3x3 central block + all indirect and both mutual terms.
    ar=3*((1+CM)*st['j']+2*CM*pl['j']+25*((M+1)*2*V+64*(U+V)))
    D0=K*((M+1)*b(-79)+N*(R((M+1)*(M+2),2)*pw+b(tails[28])))
    return dict(star=st,pair=pl,E=E,D=D,A=A,L=L,Q=Q,ar=ar,D0=D0)
G=R(3,4)
EB=R('3e-37')
DB=R('5e-16')
def position(B,r):return ((1+H)*B*r+H*8*U+H**2*EB/2)/G
def rate(B,C,r):
    return C/G*(EB+64*U+(DB+64*K*V)*r+80*position(B,r)**2)
def compare(B,C,years,rho,cap):
    check(B>0 and C>0 and years>0 and rho>=0 and cap>0,'comparison inputs')
    first=C*(rho+U)
    p=position(B,cap)
    delta=32*years*rate(B,C,cap)
    check(first+delta<=cap,'not enough margin')
    check(p<R('.001') and B*cap<=R('1e-12'),'position/vertex')
    return dict(B=B,C=C,years=years,rho=rho,initial=first,increment=delta,usage=(first+delta)/cap,
        cap=cap,position=p,vertex=B*cap)
def to_float(r):
    if isinstance(r,dict):return {k:to_float(v) for k,v in r.items()}
    if isinstance(r,list):return list(map(to_float,r))
    if isinstance(r,R):return float(r)
    return r
if __name__=='__main__':
    import json
    print(json.dumps(to_float(prove()),indent=2))
    for B,C in [(R('1.6'),6*10**7),(2,7*10**7),(3,8*10**7),(5,10**8)]:
        cap=R('2e-19')
        T=125000
        print('B, C, cap, growth/cap, rho available',float(B),C,float(cap),float(32*T*rate(B,C,cap)/cap),float((cap-32*T*rate(B,C,cap))/C-U))
