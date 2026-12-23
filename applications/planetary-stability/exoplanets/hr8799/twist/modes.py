"""Enclose simple Floquet eigenvectors and test all divisors through order four."""
from close import *
from itertools import combinations_with_replacement

def masses(k):
    m=list(map(rational,C))
    tot=1+sum(m)
    return AM([[256*((m[i//k] if i==j else 0)-m[i//k]*m[j//k]/tot
                 if i%k==j%k else 0) for j in range(4*k)] for i in range(4*k)])
def symplectic(k):
    H=masses(k)
    n=4*k
    J=AM(2*n,2*n)
    for i in range(n):
        for j in range(n):
            J[i,n+j]=H[i,j]
            J[n+j,i]=-H[i,j]
    check(norm(J)<2 and norm(J.inv())<2,'symplectic matrix bounds')
    return J
def ball(z,r):
    e=eps(r)
    return Z(z.real+e,z.imag+e)

def pair(M,H,l,w):
    # Complex sup norm. Each coordinate of the solution is in the complex
    # disk about the midpoint. Rectangles enclose the disks on output.
    l=l.mid()
    n=M.nrows()
    i=max(range(n),key=lambda j:w[j].abs_upper())
    f=w[i]
    q=[(t/f).mid() for t in w]
    A0=M-ID(n)*l
    z=ZM([[t] for t in q])
    residual=ZM((A0*z).tolist()+[[q[i]-1]])
    J=ZM([r+[-a] for r,a in zip(A0.tolist(),q)]+[[int(j==i) for j in range(n)]+[0]])
    b=J.mid().inv().mid()
    u=entry(b*residual)
    d=norm(ID(n+1)-b*J)
    h=norm(b)
    r=None
    for p in range(62,11,-1):
        radius=A(10)**(-p)
        if u+(d+h*radius)*radius<radius and d+2*h*radius<1:
            r=radius
            break
    check(r is not None,'simple eigenpair '+str((u,d,h)))
    eig=ball(l,r)
    W=ZM([[ball(t,r)] for t in q])
    denom=(W.conjugate().transpose()*H*W)[0,0]
    check(0 not in denom.imag and 0 in denom.real,'Krein pairing')
    check((M*W-W*eig).contains(ZM(n,1)) and 1 in abs(eig),'eigenpair consistency')
    return dict(value=eig,column=W,pairing=denom,majorant=[u,d,h,r],lock=i)

def isolate(M,k):
    n=8*k
    J=symplectic(k)
    check((M.transpose()*J*M-J).contains(AM(n,n)),'symplectic consistency')
    vals,cols=ZM(M.mid()).eig(right=True,algorithm='approx')
    choices=[]
    for i,v in enumerate(vals):
        if v.imag>A('0.01'):
            w=[cols[j,i] for j in range(n)]
            choices.append(pair(M,J,v,w))
    check(len(choices)==(6 if k==2 else 4),'positive spectral count')
    choices.sort(key=lambda t:float(t['value'].arg()))
    check(all(a['value'].arg()<b['value'].arg() for a,b in zip(choices,choices[1:])),'pair separation')
    return choices

def divisors(values,degree=4):
    # Cancel opposite copies of one frequency before enumerating.
    n=len(values)
    z=values+[t.conjugate() for t in values]
    d=[]
    for k in range(1,degree+1):
        count=0
        low=A(4);word=None
        for seq in combinations_with_replacement(range(2*n),k):
            if any(j-n in seq for j in seq if j>=n):continue
            val=(math.prod(z[i] for i in seq)-1).abs_lower()
            check(val>0,'resonance '+str(seq))
            count+=1
            if val<low:
                low=val;word=[j+1 if j<n else n-j-1 for j in seq]
        expected=sum(2**h*math.comb(k-1,h-1)*math.comb(n,h) for h in range(1,min(n,k)+1))
        check(count==expected,'resonance count')
        d.append((count,low,word))
    return d

def distinguish(M,N,a):
    plane=isolate(M,2)
    normal=isolate(N,1)
    # Spatial rotations changing angular momentum give the pair exp(+-i*angle).
    # All other normal modes survive reduction by three-dimensional rotations.
    phase=Z((1-a*a)/(1+a*a),-2*a/(1+a*a))
    hit=[i for i,w in enumerate(normal) if 0 in (w['value']-phase)]
    check(len(hit)==1,'angular momentum direction')
    i=hit[0]
    phys=plane+normal[:i]+normal[i+1:]
    allm=phys+[normal[i]]
    diag={}
    for mode,c in [('all',allm),('spatial',phys),('plane',plane)]:
        diag[mode]=divisors([w['value'] for w in c])
    return allm,diag
