"""Recompute the forces and full derivative by barycentric summation.

These are bug-detection checks. Global validation uses the inequality proof
and the entire run, not the sampled times in this regression test.
"""
import argparse,sys,subprocess,math,json,random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from model import M as MASS, BASE, Q as Q0, V as V0
from itertools import combinations
from fractions import Fraction as R
I=1<<160
V=1<<96
N,K=27,54
def check(t,why):
    if not t: raise ValueError(why)
def chunks(x,k):return [x[i:i+k] for i in range(0,len(x),k)]
def load(file,skip=0,half=0,exe=BASE/'dump-ss9',bodies=9,corner=None):
    N,K,edges=3*bodies,6*bodies,bodies*(bodies+1)//2
    data=subprocess.check_output([exe,file,str(skip),str(half)])
    head,raw=data.split(b'\n',1)
    tag,p,m,h,ok=head.decode().split()
    if tag!='JET' or not int(ok):raise ValueError('Selected a rejected proposal, request a half step')
    p,m,h=int(p),int(m),int(h)
    loc=0
    def take(n,w=16):
        nonlocal loc
        k=loc;loc+=w*n
        return [int.from_bytes(raw[i:i+w],'little',signed=True) for i in range(k,loc,w)]
    st=take(K,24);F=take(K*K)
    if corner is not None:corner.update(state=st,frame=chunks(F,K))
    X=chunks(take((p+3)*N,24),N)
    Y=chunks(take((m+3)*K*N),K*N)
    SW=chunks(take(edges*2*(p+1),24),2*(p+1))
    J=chunks(take(edges*10*(m+1)),10*(m+1))
    A=chunks(take((m+1)*N*N),N*N)
    check(loc==len(raw),'wrong serialization')
    check(X[0]==st[:N] and X[1]==[b>>h for b in st[N:]],'initial state')
    check(Y[0]==F[:N*K] and Y[1]==[b>>h for b in F[N*K:]],'initial derivative')
    return p,m,h,X,Y,SW,J,A
def evaluate(xx,k,ex,sec=False):
    a=[0]*len(xx[0])
    for n in range(len(xx)-1,1 if sec else -1,-1):
        m=n*(n-1) if sec else 1
        a=[(b*k>>3)+c*(m<<ex) for b,c in zip(a,xx[n])]
    return a
def direct(X,Y,h,MASS=MASS):
    K=6*(len(MASS)-1)
    bits=272; U=1<<bits
    masses=[round(s*U/1024) for s in MASS]
    de,df=0,0
    for k in (0,1,3,4,7,8):
        q=[[0]*3]+chunks(evaluate(X,k,bits-160),3)
        f=[[0]*(3*K)]+chunks(evaluate(Y,k,bits-96),3*K)
        acc=[[0]*3 for _ in range(len(MASS))]
        dacc=[[0]*(3*K) for _ in range(len(MASS))]
        for i,j in combinations(range(len(MASS)),2):
            d=[x-y for x,y in zip(q[j],q[i])]
            s=sum(x*x for x in d)>>bits
            r=math.isqrt(U**3//s)
            beta=r*r*r>>(2*bits)
            w=[m*beta>>bits for m in (masses[j],-masses[i])]
            b=[x-y for x,y in zip(f[j],f[i])]
            prod=[(3*sum(d[a]*b[a*K+c] for a in range(3)))//s for c in range(K)]
            db=[v-(d[t//K]*prod[t%K]>>bits) for t,v in enumerate(b)]
            for l,y in zip((i,j),w):
                for a in range(3):acc[l][a]+=d[a]*y>>bits
                for c,z in enumerate(db):dacc[l][c]+=z*y>>bits
        a=[z-u for row in acc[1:] for z,u in zip(row,acc[0])]
        b=[z-u for row in dacc[1:] for z,u in zip(row,dacc[0])]
        ax=evaluate(X,k,bits-160+2*h,True)
        ay=evaluate(Y,k,bits-96+2*h,True)
        de=max(de,max(abs(i-j) for i,j in zip(ax,a)))
        df=max(df,max(sum(abs(i-j) for i,j in zip(aa,bb)) for aa,bb in zip(chunks(ay,K),chunks(b,K))))
    check(de*10**36<U and df*10**14<U,('sampled defects',de/U,df/U))
    return dict(sample_max_accel=de/U,sample_max_tangent_row=df/U)
def poly(a,b,n):
    return sum(a[k]*b[n-k] for k in range(n+1))
def exact(p,m,h,X,Y,SW,J,A,allcols=False,MASS=MASS):
    B=len(MASS)-1;N=3*B;K=6*B
    # All coefficients are compared as signed integers, including all
    # edge polynomials. Matrix products may be restricted to selected columns.
    errors={}
    def track(key,n,lim):
        if abs(n)>lim: raise ValueError((key,n,lim))
        errors[key]=max(errors.get(key,0),abs(n))
    mu=[round(I*s/MASS[0]) for s in MASS[1:]]
    kappa=round(I*MASS[0]/1024)
    acc=[[0]*N for n in range(p+1)]
    jam=[[[0]*N for j in range(N)] for n in range(m+1)]
    pairs=[(i,B) for i in range(B)]+list(combinations(range(B),2))
    for (i,j),sw,jets in zip(pairs,SW,J):
        s,w=chunks(sw,p+1)
        r,*other=chunks(jets,m+1)
        e=other[:3];js=other[3:]
        d=[[x[3*i+a]-(x[3*j+a] if j<B else 0) for x in X] for a in range(3)]
        for n in range(p+1):
            track('distance_grid',s[n]*I-sum(poly(v,v,n) for v in d),3*(n+4)*I)
            if n==0:
                u=math.isqrt(I**3//s[0])
                track('initial_radial_grid',w[0]-(kappa*u**3//I**3),1<<22)
            else:
                rem=sum((2*n+k)*s[k]*w[n-k] for k in range(n+1))
                track('radial_grid',rem,I*((1<<24)+10*n+3*n*(n+4)))
            for a in range(3):
                g=poly(d[a],w,n)
                if j==B:
                    acc[n][3*i+a]-=g*I
                    for k in range(B):acc[n][3*k+a]-=g*mu[i]
                else:
                    acc[n][3*i+a]-=g*mu[j];acc[n][3*j+a]+=g*mu[i]
            if n>m:continue
            track('tidal_scalar_grid',poly(s,r,n)-w[n]*V,I*((1<<16)+520*(n+1)))
            for a in range(3):
                track('tidal_vector_grid',poly(d[a],r,n)-e[a][n]*I,I*(520*(n+1)))
            l=0
            for a in range(3):
                for b in range(a,3):
                    t=js[l][n];l+=1
                    track('tidal_matrix_grid',(w[n]*V if a==b else 0)-3*poly(e[a],d[b],n)-t*I,I*800*(n+1))
                    for x,y in ([(a,b),(b,a)] if a!=b else [(a,b)]):
                        if j==B:
                            jam[n][3*i+x][3*i+y]-=t*I
                            for q in range(B):jam[n][3*q+x][3*i+y]-=t*mu[i]
                        else:
                            for q,z in ((i,-mu[j]),(j,mu[i])):
                                jam[n][3*q+x][3*i+y]+=t*z
                                jam[n][3*q+x][3*j+y]-=t*z
    for n in range(p+1):
        f=(n+1)*(n+2)<<(2*h)
        for x,y in zip(X[n+2],acc[n]):
            track('accel_grid',f*x*I*I-y,I*I*((1<<20)+2*(n+4)+100))
    for n in range(m+1):
        f=(n+1)*(n+2)<<(2*h)
        for i in range(N):
            for j in range(N):
                track('assembly_grid',A[n][i*N+j]*I-jam[n][i][j],2000*I)
            for c in (range(K) if allcols else [0,5,17,28,K-10,K-1]):
                z=sum(A[k][i*N+j]*Y[n-k][j*K+c] for k in range(n+1) for j in range(N))
                track('variation_grid',f*Y[n+2][i*K+c]*V-z,V*((1<<17)+N*(n+1)*(1<<20)))
    return dict(tested_columns=K if allcols else 6,
                **{k:float(v/d) for k,v,d in [('max_wrong_S_ulp',errors['distance_grid'],I),('max_radial_eq_ulp',errors['radial_grid'],I),('max_accel_eq_ulp',errors['accel_grid'],I*I),('max_matrix_eq_ulp',errors['variation_grid'],V)]})
def run(file,skip,half,deep,full,exe,mass=MASS):
    p,m,h,x,y,sw,j,a=load(file,skip,half,exe,len(mass)-1)
    result=dict(checkpoint=str(file),skipped=skip,half=half,**direct(x,y,h,mass))
    if deep:result.update(exact(p,m,h,x,y,sw,j,a,full,mass))
    return result
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('paths',nargs='+',type=Path)
    ap.add_argument('--skip',type=int,default=0);ap.add_argument('--half',type=int,default=0)
    ap.add_argument('--deep',action='store_true');ap.add_argument('--full',action='store_true')
    ap.add_argument('--exe',type=Path,default=BASE/'dump-ss9')
    a=ap.parse_args()
    for f in a.paths:print(json.dumps(run(f,a.skip,a.half,a.deep or a.full,a.full,a.exe.resolve())),flush=True)
