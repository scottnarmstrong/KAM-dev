"""A comparison using componentwise integrals of the ODE residuals.

Unlike a horizon projection, evaluation on contiguous SS9 summaries uses
only data those summaries actually contain. See notes/integrated.tex.
"""
from pathlib import Path
from fractions import Fraction as R
import argparse,sys,math,json
from report import BASE,up,down,check,PAIRS,MASS,rows,joint,sqrtlo,elements
from majorants import K,M,N,P,G,H,U,V,CM,b,prove,EB,DB,to_float
from propagate import force_coeff,GRID,RATE,history,certify

KM=R('.04')
C=[x/MASS[0] for x in MASS]
DEL=b(-142)+5*U
TOTAL_R=R('1e-29')
def geom(data):
    check(len(data)==45,'distance count')
    dist=[]
    for i,z in enumerate(data):
        t=z*b(-48)-R('1e-30')
        r=down(sqrtlo(t),10**8)
        check(r>=R('.27' if i<9 else '.12') and r**2<=t,'lower nominal distances')
        dist.append(r)
    return dist

def integrated_edge(r,ts,tw,tg):
    """Mean absolute error in one component of the nominal edge force."""
    check(R('.12')<=r<128,'radius')
    pu=sum(R(i+3,i+1)*U for i in range(P+1))
    eS=3*(pu+ts/(P+2))
    # Bound S0 sum_{n<=P} |W_n| by the binomial series and the
    # coefficient residual. This also covers the top coefficient.
    ww=8*(KM/r+8192*300*U+TOTAL_R)
    # S0*W0 uses the reciprocal square root. Allow the relative
    # 3/2 power error in addition to the product error.
    ww+=8*KM/r*2*(DEL+5*8192*U)
    rn=sum((b(-136)/n+10*U) for n in range(1,P+1))
    head=2*ww+rn
    kr=DEL+4*P*(1+DEL)*U
    # For 2 S W'+3 S' W, normalized double integration gives weight
    # 1/(n(n+1)). The S0 term uses S0/sqrt(min S)<=2 sqrt(S0).
    u=sum((10*(1+DEL)*U+(2+R(1,n))*(n+3)*U)/(n+1) for n in range(1,P+1))
    v=sum(10*U/(n+1) for n in range(1,P+1))
    # Denominator of the radial error can be taken from this edge.
    initial=R('1.01')*(2*KM*(DEL/r**2+20*U)+300*U*4*91)
    radial=R('1.6')*((kr*head/2+u+3*tw/(P+2))/r+182*v)
    value=initial+radial+R('.07')*eS/r**4+pu+tg/(P+2)
    return up(value,10**55),up(ww/r**2,10**12)

def acceleration(dists,tails,p):
    check(p['star']['radial']<=TOTAL_R and p['pair']['radial']<=TOTAL_R,'radial total')
    check((1+2*CM)<2 and sum(C[1:])+9*U<=CM,'mass sums')
    # Coefficient norms of X_i-X_j and W, times the actual rounded
    # mass coefficients, give a separate bound on the acceleration.
    es=[]; weights=[]
    for k,r in enumerate(dists):
        m=0 if k==0 else 7 if k<9 else 14 if k<17 else 21
        E,W=integrated_edge(r,*(b(i) for i in tails[m:m+3]))
        es.append(E);weights.append(W)
    def assemble(values):
        ind=sum((C[i+1]+U)*values[i] for i in range(9))
        direct=[values[i]+ind for i in range(9)]
        for (i,j),v in zip(PAIRS[9:],values[9:]):
            direct[i-1]+=(C[j]+U)*v
            direct[j-1]+=(C[i]+U)*v
        return max(direct)
    pe=assemble(es)
    w=assemble(weights)
    la=(128+2*(P+2))*w+U*10**7
    check((1+2*CM)*sum((i+3)*U for i in range(P+1))+17*5*(P+1)*U<U*10**7,
          'acceleration coefficient allowance')
    # n-th residual of (n+1)(n+2) X_{n+2}/h^2. The floor of invacc
    # has error <= U, the multiply < 5U and the final shift < U.
    step=min(sum(b(-140)/(n+1) for n in range(P+1)),
        ((P+2)*la+(5+64)*sum(n+2 for n in range(P+1)))*U)
    assembly=17*(5*U*sum(R(1,n+1) for n in range(P+1))+5*U)
    return dict(mean=pe+step+assembly,force=pe,series=step,rounding=assembly,
           norm_acceleration=la,star_max=max(es[:9]),pair_max=max(es[9:]))
def ar_sup(p):
    return 3*((1+CM)*p['star']['j']+2*CM*p['pair']['j']+
              25*(2*(M+1)*V+64*(U+V)))

def transport(B,tails,p,threshold=13):
    # The low-level product error is uniform per entry. After integration
    # each degree-n sum of n+1 products costs one product per inner index.
    pw=2*b(threshold-91)+2*b(-89)+b(-92)
    d0=K*((M+1)*b(-79)+N*(R((M+1)*(M+2),2)*pw+b(tails[28])))
    d1=K*(sum(b(-79)/(n+1) for n in range(M+1))+N*((M+1)*pw+b(tails[28])/(M+2)))
    a=ar_sup(p)
    den=1-H**2*(8+a)/2
    check(den>0,'linearized motion')
    Y=((1+H)*B+8*H*K*V+H**2*d0/2)/den
    return dict(mean=d1+a*Y,mixed=d1,entry_to_row=a,Y=Y,sup=d0+a*Y)

def bounds(table,threshold=13):
    tails=[max(x) for x in zip(*(q['tail'] for q in table))]
    low=[min(z) for z in zip(*(q['sq'][::2] for q in table))]
    B=max(t['B'] for t in table)
    p=prove(tails,threshold)
    a=acceleration(geom(low),tails,p)
    d=transport(B,tails,p,threshold)
    E=min(a['mean'],p['E'])
    D=min(d['mean'],p['D'])
    L,Q,rs,rp=force_coeff(table)
    return dict(B=B,C=max(t['C'] for t in table),L=L,Q=Q,G=1-L*H**2/2,
        rs=rs,rp=rp,tails=tails,E=up(E,10**49),D=up(D,10**28),sup_E=EB,
        threshold=threshold,acceleration=a,variation=d)
def constants(par,B):
    g=par['G']
    check(G<=g<1 and 0<B<=65 and par['Q']<=80,'comparison constants')
    return ((1+H)*B/g,(H*8*U+H**2*par['sup_E']/2)/g)
def charge(par,t,B,C0,r):
    m,q=constants(par,B)
    return t*C0/par['G']*(par['E']+64*U+(par['D']+64*K*V)*r+par['Q']*(m*r+q)**2)
def parameters(par,years,B=None,C0=None,cap=None):
    if B is None:B=par['B']
    if C0 is None:C0=par['C']
    B,C0=R(B),R(C0)
    check(C0>0 and years>0,'positive duration')
    p,q=constants(par,B)
    t=32*years
    k=t*C0/par['G']
    r1=1-k*(par['D']+64*K*V+2*par['Q']*p*q)
    r2=k*par['Q']*p**2
    if cap is None:cap=max(R(0),r1/(2*r2))
    cost=charge(par,t,B,C0,cap)
    radius=(cap-cost)/C0-U
    rem=r1*cap-r2*cap*cap-k*(par['E']+64*U+par['Q']*q*q)
    check(rem==radius*C0+U*C0,'radius identity')
    return dict(B=B,C=C0,years=years,E=par['E'],D=par['D'],cap=cap,
         rho_max=radius,vertex=cap*B,position=p*cap+q,increment=cost,
         feasible=(radius>=0 and cap*B<=R('1e-15') and p*cap+q<R('1e-12')))

def plan(table):
    z=[]
    for threshold in (13,9,0):
        par=bounds(table,threshold)
        for t,B,C0 in [(1000000,4,10**9),(1000000,8,2*10**9),
              (10000000,3,2000000000),(10000000,4,3000000000),(10000000,6,4000000000)]:
            # Re-estimate Y with the proposed B throughout the longer run.
            p=prove(par['tails'],threshold)
            d=transport(R(B),par['tails'],p,threshold)
            pc=dict(par,D=up(min(d['mean'],p['D']),10**28))
            z.append(dict(threshold=threshold,**parameters(pc,t,B,C0)))
    return z
def analyze(paths,prefix=False,design=False,frame=BASE/'inputs/frame.txt',cap=None):
    rr,files=joint(paths,prefix,frame)
    par=bounds(rr)
    check(par['E']<=EB and par['D']<=DB,'guard vs plain')
    years=rr[-1]['end']//128
    p=parameters(par,years,cap=cap)
    res=dict(model='SS9-1969',years=years,files=files,measured=par,comparison=p)
    if design:res['conditional_only']=plan(rr)
    return res
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--design',action='store_true',help='show conditional longer-horizon estimates')
    a.add_argument('--frame',type=Path,default=BASE/'inputs/frame.txt')
    a.add_argument('--exact',action='store_true');a.add_argument('--cap',type=R)
    o=a.parse_args()
    res=analyze(o.paths,o.prefix,o.design,o.frame,o.cap)
    print(json.dumps(res if o.exact else to_float(res),default=str,indent=2))
