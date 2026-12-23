"""Exhaustive Neptune-Pluto radial crossings on full ten-body paths.

Rational comparison, uniform curvature, and annual observations only.
See formal/million/pilots/YearBend.lean for a version with fixed constants.
The code here recomputes the constants for each contiguous integration.
"""
from chain import Path,ROOT,NAMES,R,check,sha,read,records,report,to_float,check_manifest
from report import up,down,sqrthi
from model import M
from collect import digests,both
import argparse,json

GRID=1<<56
ERR=128
ROUND=10**14
S=GRID**2

def bounds(r):
    check(r['comparison']['vertex']<=R(1,10**15),'annual observation allowance')
    check((1+R(GRID,10**15))<=ERR,'coordinate conversion')
    check(r['model']=='SS9-1969' and len(r['orbits'])==9,'ten-body model')
    def sep(i,j):
        a,b=sorted((i,j))
        x,y=r['distances_AU'][NAMES[a]+' / '+NAMES[b]]
        check(0<x<=y,'separation')
        return x
    def body(i):
        d=r['orbits'][NAMES[i]]
        a,b=d['a_AU']
        x,y=d['r_AU']
        check(0<x<=y and 0<a<=b,'orbit shape')
        # Sum direct and indirect acceleration magnitudes, omitting i.
        e=sum(M[j]*(sep(0,j)**(-2)+sep(i,j)**(-2)) for j in range(1,10) if j!=i)
        return x,y,1/b,1/a,up(e,ROUND)
    p,q,l,m,d=body(9)
    n,o,L,H,D=body(8)
    P=M[0]+M[9];N=M[0]+M[8]
    # f''/2 = P/rP - N/rN + N/aN - P/aP + perturbation.
    lo,hi=N*L-P*m,N*H-P*l
    full=(lo+P/q-N/n-q*d-o*D,hi+P/p-N/o+q*d+o*D)
    K=up(2*max(map(abs,full)),ROUND)
    # A zero and a stationary point in a year imply |f| <= K throughout.
    # This also follows from the interpolation remainder for any year
    # whose two endpoints have magnitude <= K/2.
    limit=min(q,sqrthi(o**2+K))
    b=P*K/(p*n*(p+n))+abs(P-N)/n+limit*d+o*D
    lower=down(2*(lo-b),ROUND)
    # The global absolute bound also holds in the local region. In a short
    # run its upper bound can be tighter than the one from local convexity.
    upper=min(K,up(2*(hi+b),ROUND))
    check(0<lower<=upper<=K,'local convexity')
    return dict(abs_global=K,local=[lower,upper],outer_force=[D,d],pluto_local_max=up(limit,ROUND))

def endpoint(row):
    # f and f' times 2^112. The speeds in annual.bin are divided by 32.
    q=row[22:28]
    v=row[49:55]
    z=sum((1 if j>=3 else -1)*u*u for j,u in enumerate(q))
    e=sum(ERR*(2*abs(u)+ERR) for u in q)
    s=64*sum((1 if j>=3 else -1)*x*y for j,(x,y) in enumerate(zip(q,v,strict=True)))
    a=64*sum(ERR*(abs(x)+abs(y)+ERR) for x,y in zip(q,v,strict=True))
    check(abs(z)>e,'radial order ambiguous at year '+str(row[0]))
    return z-e,z+e,s-a,s+a

def chord_test(x,y,h):
    # Test 2*(sqrt(x)+sqrt(y))^2 > h without squaring a negative side.
    w=h-2*(x+y)
    return w<0 or 16*x*y>w*w

def positive_year(a,b,m,M):
    """Both observations are positive. Return an exact count or None."""
    if chord_test(a[0],b[0],M):return 0,'chord'
    # With a root, both endpoints are positive and some derivative is zero.
    # The entire interval must be strictly convex with curvature in [m,M].
    # A one-sided supporting quadratic can then exclude any root.
    if a[2]>=0 or b[3]<=0:return 0,'endpoint slope'
    if a[2]**2 < 2*m*a[0] or b[3]**2 < 2*m*b[0]:return 0,'lower quadratic'
    # To force two crossings we need convexity even before a root is known.
    # Require both endpoints <= M/2 <= K/2, then |f|<=5K/8 on this interval.
    if 2*max(a[1],b[1])<=M:
        if not chord_test(a[1],b[1],m) and 16*a[1]*b[1]<(m-2*(a[1]+b[1]))**2:
            return 2,'upper chord'
        if ((-M<a[3]<0 and a[3]**2>2*M*a[1]) or
            (0<b[2]<M and b[2]**2>2*M*b[1])):
            return 2,'upper quadratic'
    return None,'undecided'

def analyze(paths,r):
    curv=bounds(r)
    m,M=curv['local']
    # Scale the endpoint integers once. Exact threshold comparisons require
    # a common denominator for the two nearby curvature bounds.
    low=int(m*ROUND)*S; high=int(M*ROUND)*S
    check(low==m*ROUND*S and high==M*ROUND*S,'curvature rounding')
    far=high//(2*ROUND)
    meta=[dict(item) for item in r['files']]
    previous=None
    changes=[];doubles=[];critical=[];unresolved=[]
    signs=[0,0]
    for row in records(paths,meta,save=True):
        t=row[0]
        now=endpoint(row)
        signs[int(now[0]>0)]+=1
        if previous is not None:
            a,b=previous,now
            if (a[0]>0)!=(b[0]>0):changes.append([t-1,1 if b[0]>0 else -1])
            elif a[0]>0 and max(a[0],b[0])<=far:
                n,why=positive_year([u*ROUND for u in a],[u*ROUND for u in b],low,high)
                if n is None:unresolved.append(t-1)
                if n==2:doubles.append(t-1)
                critical.append(dict(year=t-1,tests=why,roots=n,
                    left=[R(u,S) for u in a],right=[R(u,S) for u in b]))
        previous=now
    check(meta==r['files'] and t==r['years'] and sum(signs)==t+1,'sample stream')
    count=len(changes)+2*len(doubles)
    return dict(years=t,steps=r['steps'],model=r['model'],files=r['files'],method=r['method'],
        rho=r['comparison']['rho'],curvature=curv,integer_dates_by_sign=signs,
        annual_sign_changes=len(changes),additional_pairs=len(doubles),at_least=count,
        transverse_roots=count if not unresolved else None,unresolved_intervals=unresolved,
        tested_positive_years=critical,pairs=doubles,changes=changes)

def run(paths,dst,prefix,rho,method,production,recheck):
    paths=[p.resolve() for p in paths]
    if recheck:
        check_manifest(dst/'inputs.sha256')
        check_manifest(dst/'outputs.sha256')
    else:
        dst.mkdir(parents=True,exist_ok=False)
        (dst/'exact').mkdir()
    r,raw,*_=report(paths,prefix,rho,method,production)
    v=analyze(paths,r)
    d={k:a for k,a in v.items() if k not in ('files','changes','tested_positive_years')}
    d['positive_years_tested']=[e['year'] for e in v['tested_positive_years']]
    if recheck:
        for name,value in [('summary',d),('result',v)]:
            check(json.loads((dst/'exact'/f'{name}.json').read_text())==
                  json.loads(json.dumps(value,default=str)),'recomputed '+name)
    else:
        both(dst,'result',v);both(dst,'summary',d)
        digest=[*raw,Path(__file__).resolve(),ROOT/'continuation/chain.py',ROOT/'inputs/model.json',
                ROOT/'inputs/frame.txt',*sorted((ROOT/'validate').glob('*.py')),ROOT/'src/model.py']
        digests([p.resolve() for p in digest],dst/'inputs.sha256')
        digests([p for p in dst.rglob('*') if p.is_file()],dst/'outputs.sha256')
        check_manifest(dst/'inputs.sha256');check_manifest(dst/'outputs.sha256')
    print(json.dumps(to_float(d),indent=2))
    check(not v['unresolved_intervals'],'additional local measurements needed')

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path)
    opt=a.add_mutually_exclusive_group()
    opt.add_argument('--prefix',action='store_true')
    opt.add_argument('--production',action='store_true')
    a.add_argument('--recheck',action='store_true')
    a.add_argument('--out',type=Path,required=True)
    a.add_argument('--rho',type=R,default=R('1e-27'))
    a.add_argument('--method',choices=('plain','sharp','distances','mean'),default='mean')
    o=a.parse_args()
    run(o.paths,o.out,o.prefix,o.rho,o.method,o.production,o.recheck)
