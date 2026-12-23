"""Audit geometric diagnostics of a monitored floating-point survey.

All dates in the files are integer steps. The extra columns summarize
sample values only. They are not outward rounded continuous enclosures.
"""
import json,argparse,itertools
from compare import inspect
from survey import *
from model import arrays,NAMES
from monitor import verify,identity
K=64
PAIRS=list(itertools.combinations(range(1,10),2))
FLOOR=[.27,.67,.93,1.24,4.6,8,17,28,27]+[.14]*35+[13.]
CAP=[.51,.78,1.08,1.80,5.9,11,22,32,52]+[86.]*36
DIST=[NAMES[0]+' / '+x for x in NAMES[1:]]+[NAMES[i]+' / '+NAMES[j] for i,j in PAIRS]
LABELS=DIST+['a '+s for s in NAMES[1:]]+['e '+s for s in NAMES[1:]]+['Pluto r² − Neptune r²']


def audit(d):
    doc=json.loads(d.with_suffix('.monitor.json').read_text())
    check(doc==dict(build=verify(),result=sha(d/'result.json'),inputs=identity()),'source/replay record')
    meta,grid,knots,blocks,events=inspect(d)
    f=meta['frequency']
    ticks=meta['through']*f
    total=meta['start']*f
    z=np.fromfile(d/'ranges.f64',dtype='<f8').reshape(-1,4*K+2)
    critical=np.fromfile(d/'critical.f64',dtype='<f8').reshape(2,K,REC)
    switches=np.fromfile(d/'switches.f64',dtype='<f8').reshape(-1,3)
    check(np.isfinite(z).all() and np.isfinite(critical).all() and np.isfinite(switches).all(),'finite')
    check(np.array_equal(z[:,0],blocks[:,0]),'auxiliary dates')
    lo,lt,hi,ht=np.split(z[:,2:],4,axis=1)
    lo=-lo
    left=np.r_[total-1,z[:-1,0]]
    check((lo<=hi).all(),'reversed extrema')
    for times in (lt,ht):
        check((times==np.floor(times)).all() and ((left[:,None]<times)&(times<=z[:,:1])).all(),
              'invalid extremum time')
    check((np.diff(switches[:,0])>0).all() and (switches[:,1]*switches[:,2]<0).all() and
          (switches[:,0]>total).all() and (switches[:,0]<=ticks).all() and
          (switches[:,0]==np.floor(switches[:,0])).all(),'order changes')
    check(np.array_equal(z[:,1],np.bincount(np.searchsorted(z[:,0],switches[:,0]),minlength=len(z))),
          'change counts')
    low,high=lo.min(axis=0),hi.max(axis=0)
    jj=np.arange(K)
    for k,v in enumerate([lt[lo.argmin(axis=0),jj],ht[hi.argmax(axis=0),jj]]):
        check(np.array_equal(critical[k,:,0],v),'winner dates')
        x=values(critical[k,:,1:N+1])
        check(np.allclose(x[jj,jj],(low,high)[k],rtol=5e-12,atol=5e-12),'winner values')
    for i,(u,v) in enumerate([(lo[:,:9].min(axis=1),-blocks[:,3]),
        (lo[:,9:45].min(axis=1),-blocks[:,4]),(hi[:,:9].max(axis=1),blocks[:,5]),
        (lo[:,44],-blocks[:,7])]):
        check(np.allclose(u,v,rtol=2e-14,atol=1e-15),'separation summary '+str(i))
    h0=None
    for start in range(0,len(grid),3000):
        group=grid[start:start+3000]
        clock=group[:,0]
        x=values(group[:,1:N+1])
        if start==0:h0=x[0,63]>0
        j=np.searchsorted(z[:,0],clock)
        check((lo[j]<=x+2e-11).all() and (x<=hi[j]+2e-11).all(),'5-year points outside ranges')
        flip=np.searchsorted(switches[:,0],clock,side='right')%2
        check(np.array_equal(x[:,63]>0,np.logical_xor(h0,flip)),'change sequence inconsistent')
    return (meta,grid,knots,blocks,events),(z,critical,switches,low,high)


def values(x):
    # Heliocentric -> Jacobi by direct interior weighted sums in AU and
    # Julian years. Compute each eccentricity from the eccentricity vector.
    g=np.array(M,dtype=float)
    q=x[:,:27].reshape(-1,9,3)
    v=32*x[:,27:54].reshape(-1,9,3)
    o=np.zeros((len(q),K))
    norm=lambda x:np.sqrt(np.sum(x*x,axis=-1))
    o[:,:9]=norm(q)
    for k,(i,j) in enumerate(PAIRS):o[:,k+9]=norm(q[:,i-1]-q[:,j-1])
    for j in range(9):
        mu=g[:j+2].sum()
        def jacobi(y):
            return y[:,j]-np.einsum('j,ijk->ik',g[1:j+1],y[:,:j])/g[:j+1].sum()
        r,w=jacobi(q),jacobi(v)
        ir=1/norm(r)
        ww=(w*w).sum(axis=-1)/mu
        rw=(w*r).sum(axis=-1)/mu
        o[:,45+j]=1/(2*ir-ww)
        o[:,54+j]=norm((ww-ir)[:,None]*r-rw[:,None]*w)
    o[:,63]=o[:,8]**2-o[:,7]**2
    return o


def analyze(d):
    (meta,grid,knots,blocks,_),(_,critical,sw,low,high)=audit(d)
    f=meta['frequency']
    mass,q0,v0=arrays()
    initial=values(np.r_[q0.ravel(),v0.ravel()/32][None,:])[0,45:54]
    change=np.maximum(abs(low[45:54]/initial-1),abs(high[45:54]/initial-1))
    lm,hm=low[:45]-FLOOR,CAP-high[:45]
    margins=np.r_[lm,hm]
    k=int(margins.argmin())
    p=np.argmax(change)
    def worst(i):
        j=blocks[:,i].argmax()
        return dict(value=float(blocks[j,i]),year=float(blocks[j,i+7]/f))
    return dict(model='SS9-1969',evidence='floating point, endpoints of numerical steps only',
        result=sha(d/'result.json'),monitor=sha(d.with_suffix('.monitor.json')),
        start=meta['start'],through=meta['through'],tick_per_year=f,
        times_examined=(meta['through']-meta['start'])*f+1,
        minimum_distance_margin_AU=float(margins[k]),critical_pair=DIST[k%45],
        critical_side='lower' if k<45 else 'upper',bands_passed=bool(np.all(margins>0)),
        frame=dict(forward=worst(1),inverse=worst(2),ratios=[worst(1)['value']/2.2,worst(2)['value']/650e6]),
        jacobi_max_relative_change=float(change[p]),most_variable=NAMES[p+1],
        changes={name:float(c) for name,c in zip(NAMES[1:],change,strict=True)},
        order_switches=len(sw),order_first_and_last_years=[] if not len(sw) else
            [float(sw[0,0]/f),float(sw[-1,0]/f)],
        ranges={s:dict(minimum=float(x),maximum=float(y),first_min_year=float(critical[0,i,0]/f),
                       first_max_year=float(critical[1,i,0]/f))
                for i,(s,x,y) in enumerate(zip(LABELS,low,high,strict=True))})


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('run',type=Path)
    p.add_argument('--out',type=Path)
    a=p.parse_args()
    res=analyze(a.run)
    if a.out:save(a.out,res)
    print(json.dumps({k:v for k,v in res.items() if k!='ranges'},indent=2))
