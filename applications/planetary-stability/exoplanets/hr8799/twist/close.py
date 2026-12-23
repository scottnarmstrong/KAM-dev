"""Contraction at the refined s=0 center and a frame around the true flow."""
from basics import *

def tubes(size):
    # The exact local states and local first derivatives jump by at most
    # e and d respectively. Y^{-1} carries the differences across each jump.
    B,C,Q,T,m=2001,5000,100,75,PANELS
    e=R('1e-77')
    d=R('1e-71')
    check(A(1).exp()*1500<C and T*HP==m,'inverse bounds')
    check(R(7,2)*R('.04')/R('.27')**3*R('1.06')<8 and
          9*R('.04')/R('.27')**4*R('1.1')<Q,'field bounds')
    cap=2*(size+m*C*e)
    delta=B*cap
    expense=m*C*(e+d*cap)+T*C*Q*delta**2
    check(size+expense<cap and delta<R('1e-6'),'state tube')
    beta=C*(m*d+T*2*Q*delta*B)
    check(beta<R('0.01'),'derivative tube')
    return delta,B*beta/(1-beta)

def analytic(delta,v):
    # Continuation of the exact global trajectory to each panel disk.
    # L=100. exp(10*5/8)<1000. Difference of positions is bounded first,
    # then the frame by another Volterra inequality with D^2A <= 1e5.
    r=R(RATIO,HP)
    check(r==R(5,8) and rational(10*r).exp()<1000,'disk exponent')
    d=2000*delta
    check(d<R('0.001'),'orbit displacement on disk')
    e=1000*(2*v+r**2*100000*d*4000)
    check(e<10 and 4000+e<4100,'frame on disk')
    return d,e

def column(v):return AM([[u] for u in v])
def spin(q):
    y=q.entries()
    return column([(-1 if not j%2 else 1)*y[j^1] for j in range(len(y))])
def restrict(x):return AM([x.tolist()[i] for i in ROWS])
def jacobian(a,u,U):
    P=polar(a)
    F=P*U-ID(16)
    g=spin(P*u)*(-2/(1+a*a))
    rows=F.tolist()
    return AM([[rows[i][j] if j<16 else g[i,0] for j in COLS] for i in ROWS])
def fixed(out,proposal=DIR/'focus'/'center.json',power=49,validate=True):
    setup()
    p=json.loads((out/'endpoint.json').read_text())
    check(p['panel_count']==PANELS and p['proposal_digest']==digest(proposal),'endpoint metadata')
    if validate:check(p['sampling_digest']==digest(out/'gauss.bin'),'gauss data')
    end=readarr(p['x']).transpose()
    F=readarr(p['F'])
    G=readarr(p['G'])
    x=center(proposal)
    a=x[-1]
    q=column(x[:-1])
    d0,v0=tubes(R(0))
    r=R(1,10**power)
    check(35<=power<=62,'radius')
    d,v=tubes(r)
    disk=analytic(d,v)
    x0=around(q,rational(r))
    t=a+eps(rational(r))
    u=around(end,rational(d))
    U,V=around(F,rational(v)),around(G,rational(v))
    y=polar(a)*around(end,rational(d0))-q
    h=jacobian(t,u,U)
    inv=h.mid().inv().mid()
    k=norm(ID(14)-inv*h)
    b=entry(inv*restrict(y))
    print('center max residual',float(entry(y)),'projected correction',float(b),
          'slope',float(k),'ratio',float((b+k*rational(r))/rational(r)),flush=True)
    check(k<A('0.001') and b+k*rational(r)<rational(r),'refined contraction')
    # The remaining coordinates are checked by conservation in levels.py.
    # The Taylor tail bound is absolute, in each position component.
    tail=R(1,1000)*R(1,RATIO)**(N+1)
    check(4*36*(d+tail)<R('1e-8'),'central orbit distance allowance')
    check(entry(polar(t)*u-x0)<A('1e-24'),'omitted coordinates')
    check(abs(t)<1 and abs(t)>A('0.45'),'angle')
    print('state and derivative errors',float(d),float(v),flush=True)
    data=dict(tube=str(d),derivative=str(v),disk=list(map(str,disk)),projected=str(b),
              radius=str(r),slope=str(k),inverse=str(norm(inv)))
    # endpoints and monodromy of the true orbit
    return data,x0,t,polar(t)*U,V

if __name__=='__main__':
    data,*_=fixed(Path(sys.argv[1]),power=int(sys.argv[2]) if len(sys.argv)>2 else 49)
    print(json.dumps(data,indent=2))
