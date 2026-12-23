"""Independent differential checks on the numerical test.

In heliocentric coordinates (q,v) with the barycentre eliminated the mass
matrix is A=diag(m)-m*m^T/sum(M), tensored with the three by three identity,
where m omits the Sun. The symplectic matrix is J=[0 A;-A 0]. A transported
frame F preserves H=F^T J F. Thus H(0)^(-1) F(t)^T J gives a second estimate
of the inverse. The derivatives of energy and all three components of angular
momentum evaluate to constants on transported columns.

A survey satisfies these identities only approximately. These are checks on
floating point diagnostics, with no outward rounding or implication for a
complete arithmetic path.
"""
from geometry import audit
from survey import *
import mpmath as mp


def initial(raw):
    """Build the reference form independently with 65 decimal digits."""
    with mp.workdps(65):
        m=[mp.mpf(v.numerator)/v.denominator for v in M]
        a=mp.matrix(27,27)
        for i in range(27):
            for j in range(i%3,27,3):
                x,y=m[1+i//3],m[1+j//3]
                a[i,j]=(x if i==j else 0)-x*y/sum(m)
        j=mp.matrix(N,N)
        j[:27,27:]=a
        j[27:,:27]=-a
        p=unpack(raw)
        f=mp.matrix([[mp.mpf(str(t)) for t in r[1:]] for r in p])
        h=f.T*j*f
        hinv=mp.inverse(h)
        check(mp.mnorm(hinv*h-mp.eye(N),mp.inf)<mp.mpf('1e-50'),'reference inverse')
        def ext(v):
            return np.array([[mp.nstr(t,31) for t in r] for r in v.tolist()],dtype=np.longdouble)
        return ext(j),ext(h),ext(hinv)


def gradients(x):
    """Rows are dE and dLx,dLy,dLz in the actual scaled velocity coordinates."""
    m=np.asarray([np.longdouble(t.numerator)/t.denominator for t in M])
    n=len(x)
    q,v=x.reshape(n,2,9,3).transpose(1,0,2,3)
    def weighted(r):
        center=np.sum(r*m[None,1:,None],axis=1,keepdims=True)/m.sum()
        return (r-center)*m[None,1:,None]
    p,w=weighted(v),weighted(q)
    result=np.zeros((n,4,2,9,3),dtype=np.longdouble)
    result[:,0,1]=p
    for i in range(9):
        for j in range(i+1):
            d=q[:,i]-(q[:,j-1] if j else 0)
            r2=(d*d).sum(axis=1)
            u=d*(m[i+1]*m[j]/1024/(r2*np.sqrt(r2)))[:,None]
            result[:,0,0,i]+=u
            if j:result[:,0,0,j-1]-=u
    for k,e in enumerate(np.eye(3)):
        result[:,k+1,0]=np.cross(p,e)
        result[:,k+1,1]=np.cross(e,w)
    return result.reshape(n,4,N)


def norm(x):
    return abs(x).sum(axis=-1).max(axis=-1)


def measurements(rows,forms):
    j,h,u=forms
    a=rows[:,1:N+1].astype(np.longdouble)
    f=rows[:,N+1:].reshape(-1,N,N)
    z=f.astype(np.longdouble)
    d=np.linalg.inv(f)
    t=z.swapaxes(1,2)@j
    s=u@t
    p=gradients(a)@z
    return dict(forward=norm(z),direct_inverse=norm(d),symplectic_inverse=norm(s),
                relative_inverse_difference=norm(d-s)/norm(d),
                relative_norm_difference=abs(norm(s)/norm(d)-1),
                symplectic_defect=norm(t@z-h)/norm(h),
                inverse_residual=norm(s @ z - np.eye(N)),derivatives=p)


def examine(rows,raw,freq):
    forms=initial(raw)
    ref=measurements(rows[:1],forms)['derivatives'][0]
    upper={}
    for i in range(0,len(rows),80):
        w=rows[i:i+80]
        a=measurements(w,forms)
        variation=(abs(a.pop('derivatives')-ref).sum(axis=-1)/abs(ref).sum(axis=1))
        a.update(energy_derivative_relative=variation[:,0],
                 momentum_derivative_relative=variation[:,1:].max(axis=1))
        for field,v in a.items():
            check(np.isfinite(v).all(),'invalid '+field)
            k=int(np.argmax(v))
            value=float(v[k])
            if field not in upper or upper[field]['maximum']<value:
                upper[field]=dict(maximum=value,year=w[k,0]/freq)
    return upper


def report(d):
    (meta,grid,knots,blocks,events),(_,critical,sw,lo,hi)=audit(d)
    f=meta['frequency']
    rows=np.concatenate([knots,events,critical.reshape(-1,REC)])
    _,which=np.unique(rows[:,0],return_index=True)
    records=rows[which]
    check(records[0,0]==meta['start']*f and records[-1,0]==meta['through']*f,
          'missing first or last date')
    raw=(ROOT/meta['checkpoint']).read_bytes()
    maxima=examine(records,raw,f)
    return dict(type='floating point differential diagnostics on selected samples',
                survey=sha(d/'result.json'),diagnostic=sha(Path(__file__)),
                initial=sha(ROOT/meta['checkpoint']),start=meta['start'],through=meta['through'],
                checked=len(records),maxima=maxima)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('survey',type=Path)
    a.add_argument('--out',type=Path,required=True)
    args=a.parse_args()
    res=report(args.survey)
    save(args.out,res)
    print(json.dumps(res))
