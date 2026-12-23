"""Taylor recurrences and a bound on all higher coefficients.

The variable is u in [0,1] and dt=du/HP. The quantities x and Y are
exact local flows with specified dyadic initial conditions in each panel.
"""
from basics import *
from flint import arb_series as AS

def orbit(x,n=N):
    k=rational(KAPPA)
    m=list(map(rational,C))
    xx=[[x[a],x[a+8]/HP] for a in range(8)]
    xx.extend(([A(0)]*(n+1),[A(0)]*(n+1)))
    ds=[([],[]) for _ in EDGES]
    ss=[[] for _ in EDGES]
    ww=[[] for _ in EDGES]
    for b in range(n-1):
        a=[A(0)]*8
        u=[A(0),A(0)]
        for (i,j),(dx,dy),s,w in zip(EDGES,ds,ss,ww):
            dx.append(xx[2*i][b]-xx[2*j][b])
            dy.append(xx[2*i+1][b]-xx[2*j+1][b])
            z=sum(dx[l]*dx[b-l]+dy[l]*dy[b-l] for l in range(b+1))
            s.append(z)
            if b==0:
                check(z>0,'nonzero edge')
                w.append(k/(z*z.sqrt()))
            else:w.append(-sum((2*b+l)*s[l]*w[b-l] for l in range(1,b+1))/(2*b*s[0]))
            for c,d in enumerate((dx,dy)):
                g=sum(w[l]*d[b-l] for l in range(b+1))
                if j==4:
                    a[2*i+c]-=g
                    u[c]+=m[i]*g
                else:
                    a[2*i+c]-=m[j]*g
                    a[2*j+c]+=m[i]*g
        for i in range(8):
            xx[i].append((a[i]-u[i%2])/((b+1)*(b+2)*HP**2))
    return xx[:8],ds,ss,ww

def tidal(ds,ss,ww):
    m=list(map(rational,C))
    n=len(ss[0])
    ctx.cap=n
    mat=[[[AS([],prec=n) for _ in range(dim)] for _ in range(dim)] for dim in [8,4]]
    for (i,j),d,s,w in zip(EDGES,ds,ss,ww):
        u,v=(AS(t,prec=n) for t in d)
        f=AS(w,prec=n)
        g=3*f/AS(s,prec=n)
        uv=-g*u*v
        for mat0,l,entries in ((mat[0],2,[f-g*u*u,uv,uv,f-g*v*v]),(mat[1],1,[f])):
            for p,r in enumerate(entries):
                a=p//l;b=p%l
                if j==4:
                    mat0[l*i+a][l*i+b]-=r
                    z=r*m[i]
                    for h in range(4):mat0[l*h+a][l*i+b]-=z
                else:
                    z=r*m[j]
                    mat0[l*i+a][l*i+b]-=z
                    mat0[l*i+a][l*j+b]+=z
                    z=r*m[i]
                    mat0[l*j+a][l*i+b]+=z
                    mat0[l*j+a][l*j+b]-=z
    return [[AM([[t[b] for t in row] for row in m0]) for b in range(n)] for m0 in mat]

def variational(J,M):
    h=M.nrows()//2
    pieces=M.tolist()
    y=[AM(pieces[:h]),AM(pieces[h:])/HP]
    for k in range(len(J)):
        z=J[0]*y[k]
        for j in range(1,k+1):
            z+=J[j]*y[k-j]
        y.append(z/((k+1)*(k+2)*HP**2))
    return y

def distance(p,star):
    # Squared distance of the degree-112 position polynomials. Away from the
    # minimum the constant term suffices. Subdivide only near a close pass.
    # An additional 10^-8 AU covers the discarded tail and the return tube.
    r=(A('13.8') if star else A('11.62'))+A('1e-8')
    threshold=(r/36)**2
    if p[0]-sum(a.abs_upper() for a in p.right_shift(1).coeffs())>threshold:
        return
    stack=[(0,0)]
    while stack:
        k,h=stack.pop()
        interval=A((2*k+1,-1-h),(1,-1-h))
        if p(interval)>threshold:
            continue
        check(h<20,'inconclusive separation on the panel')
        stack.extend([(2*k,h+1),(2*k+1,h+1)])


def control(x,F,G,n=N):
    # Bound a solution on the complex time disk |u| <= 5, and its first
    # variation, by induction on the partial sums with absolute coefficients.
    # Position remainder beyond degree n in this norm is at most 1/1000.
    # Allow a further 1/1000 componentwise for the nearby true flow.
    h=A(RATIO)/HP
    mass=list(map(rational,C))
    check(sum(mass)<A('0.02') and rational(KAPPA)<A('0.04'),'mass check')
    scales=[A(RATIO**b) for b in range(n+1)]
    columns=[AP([u*v for u,v in zip(p,scales)]) for p in x]
    real=[AP(p) for p in x]
    def cnorm(p):
        return sum(a.abs_upper() for a in p.coeffs()).upper()
    worst=0
    data=[]
    for i,j in EDGES:
        u0,v0=[real[2*i+c]-(real[2*j+c] if j<4 else 0) for c in range(2)]
        s0=u0*u0+v0*v0
        check(s0[0]-cnorm(s0.right_shift(1))>A('0.075'),'real distance')
        distance(s0,j==4)
        d=[columns[2*i+c]-(columns[2*j+c] if j<4 else 0) for c in range(2)]
        u,v=d
        s=u*u+v*v
        dx,dy=map(cnorm,d)
        worst=max(worst,dx,dy)
        delta=A('0.004')
        low=(s[0]-cnorm(s.right_shift(1))-2*delta*(dx+dy)-3*delta*delta).lower()
        check(low>A('0.03'),'insufficient analytic radius '+str((i,j,float(low))))
        r=max(dx,dy)+delta
        w=A('0.04')/(low*low.sqrt())
        dist=dx+dy+3*delta
        L=w*(1+3*r*dist/low)
        # If ||a||,||b||,||c|| <= 1 then |a.b| <= 3. The second and
        # third derivatives are those of kappa d (d.d)^(-3/2).
        Q=w*(3*(2*dist+3*r)/low+15*r*dist**2/low**2)
        T=w*(27/low+45*(dist**2+3*r*dist)/low**2+105*r*dist**3/low**3)
        data.append((low,(w*r).upper(),L.upper(),Q.upper(),T.upper()))
    def assemble(p):
        sun=sum(m*row[p] for m,row in zip(mass,data[:4]))
        acc=[d[p]+sun for d in data[:4]]
        factor=2**(p-1)
        for (i,j),d in zip(EDGES[4:],data[4:]):
            acc[i]+=factor*mass[j]*d[p]
            acc[j]+=factor*mass[i]*d[p]
        return max(u.upper() for u in acc)
    f,L,Q,T=[assemble(i) for i in range(1,5)]
    check(worst<A('3.5') and f<20 and L<100 and Q<100000 and T<10000000,'disk bounds')
    check(h*h*f<A('0.001')*(n+1)*(n+2),'orbit series tail')
    check(2*h*h*L<(n+1)*(n+2),'matrix series tail')
    p0=max(norm(F[0]),norm(G[0]))
    p1=max(norm(F[1]),norm(G[1]))*HP
    check(p0<1000 and p1<1000,'initial frame norm')
    # The following polynomial norm is also used to enclose the real arc.
    hi=[]
    for y in [F,G]:
        terms=[norm(z) for z in y]
        yn=sum(a*b for a,b in zip(scales,terms))
        hi.append(yn.upper())
        check(yn<2000,'variation on complex disk')
        check(sum(terms)<2000 and HP*sum(i*v for i,v in enumerate(terms))<2000,'variation on real segment')
    return [min(v[0] for v in data),worst,f,L,max(hi),Q,T]

def finish(x,F,G):
    z=[sum(u) for u in x]+[HP*sum(i*t for i,t in enumerate(u)) for u in x]
    def end(Y):
        p,v=Y[0],Y[1]
        for i,t in enumerate(Y[1:],1):
            p+=t
            if i>=2:v+=t*i
        return AM(p.tolist()+(v*HP).tolist())
    W=[end(y) for y in [F,G]]
    radius=max(a.rad() for a in z+[a for q in W for a in q.entries()])
    check(radius<A('1e-80'),'loss of working precision '+str(radius))
    return [a.mid() for a in z],W[0].mid(),W[1].mid(),radius
def panel(x,F,G,verbose=False):
    a=time.monotonic()
    q,ds,s,w=orbit(x)
    b=time.monotonic()
    H,J=tidal(ds,s,w)
    c=time.monotonic()
    y=variational(H,F)
    z=variational(J,G)
    d=time.monotonic()
    bound=control(q,y,z)
    val=finish(q,y,z)
    inverse=max(norm(F.inv()),norm(G.inv()))
    check(inverse<1500,'frame inverse')
    bound.append(inverse)
    if verbose:
        print('seconds',[round(k-l,4) for k,l in [(b,a),(c,b),(d,c),(time.monotonic(),d)]])
        print('bounds',[float(t) for t in bound],float(val[-1]))
    return val,(q,y,z),bound
if __name__=='__main__':
    setup()
    x=center(DIR/'focus/center.json')
    panel(x,ID(16),ID(8),True)
