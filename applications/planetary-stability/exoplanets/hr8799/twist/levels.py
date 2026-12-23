"""Energy and angular momentum constraints in the rotational reduction."""
from modes import *
def mass_vector_field(X):
    x=X.entries()
    q=x[:8]+[A(0),A(0)]
    m=list(map(rational,C))
    u=[A(0)]*2
    acc=[A(0)]*8
    jac=AM(8,8)
    for i,j in EDGES:
        d=[q[2*i+k]-q[2*j+k] for k in range(2)]
        r=sum(v*v for v in d)
        w=rational(KAPPA)/(r*r.sqrt())
        for a in range(2):
            f=w*d[a]
            if j==4:
                acc[2*i+a]-=f
                u[a]+=m[i]*f
            else:
                acc[2*i+a]-=m[j]*f
                acc[2*j+a]+=m[i]*f
            for b in range(2):
                k=w*(int(a==b)-3*d[a]*d[b]/r)
                if j==4:
                    jac[2*i+a,2*i+b]-=k
                    for t in range(4):jac[2*t+a,2*i+b]-=m[i]*k
                else:
                    jac[2*i+a,2*i+b]-=m[j]*k
                    jac[2*i+a,2*j+b]+=m[j]*k
                    jac[2*j+a,2*j+b]-=m[i]*k
                    jac[2*j+a,2*i+b]+=m[i]*k
    v=column(x[8:]+[a-u[i%2] for i,a in enumerate(acc)])
    return v,jac
def normal_jac(X):
    q=X.entries()[:8]+[A(0),A(0)]
    m=list(map(rational,C))
    L=AM(4,4)
    for i,j in EDGES:
        r=sum((q[2*i+k]-q[2*j+k])**2 for k in range(2))
        w=rational(KAPPA)/(r*r.sqrt())
        if j==4:
            L[i,i]-=w
            for t in range(4):L[t,i]-=m[i]*w
        else:
            L[i,i]-=m[j]*w
            L[i,j]+=m[j]*w
            L[j,j]-=m[i]*w
            L[j,i]+=m[i]*w
    return L

def generators(X):
    f,L=mass_vector_field(X)
    g=spin(X)
    df=[];dg=[];hess=[]
    for k,H in [(2,L),(1,normal_jac(X))]:
        n=4*k
        a=AM(2*n,2*n)
        b=AM(2*n,2*n)
        for i in range(n):
            a[i,n+i]=1
            for j in range(n):a[n+i,j]=H[i,j]
        if k==2:
            for i in range(2*n):b[i,i^1]=1 if i%2 else -1
        df.append(a);dg.append(b)
        J=symplectic(k)
        hess.append([-J*a,-J*b])
        for r in hess[-1]:check((r-r.transpose()).contains(AM(2*n,2*n)),'symmetry of Hessian')
    D=AM([(-symplectic(2)*v).entries() for v in (f,g)])
    check(0 not in AM([[D[i,j] for j in [8,15]] for i in [0,1]]).det(),'independent momenta')
    check(0 not in AM([[f[i,0],g[i,0]] for i in [0,7]]).det(),'transversal gauge')
    return dict(f=f,g=g,D=D,df=df,dg=dg,hess=hess)

def complete_return(X):
    # The omitted variables are two velocities. The initial state and its
    # rotated return agree in every other component. On the segment between
    # them enclose the derivative of (energy, angular momentum). Every average
    # along that segment belongs to the same entrywise interval matrix.
    Y=around(X,A('1e-24'))
    f,_=mass_vector_field(Y)
    g=spin(Y)
    D=AM([(-symplectic(2)*v).entries() for v in (f,g)])
    drop=[i for i in range(16) if i not in ROWS]
    check(drop==[8,15],'omitted coordinates')
    check(0 not in AM([[D[i,j] for j in drop] for i in [0,1]]).det(),'omitted return minor')
