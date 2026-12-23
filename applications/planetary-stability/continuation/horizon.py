"""Conditional long-term comparisons after a checked ten-body path.

No future trajectory is supplied here. Work backwards from successive upper
bounds over the *hypothetical* remaining span and check each inequality
forwards. Compare the resulting starting allowance with rigorous transport
from the actual saved epoch, with all past changes of basis included.
"""
from chain import Path,R,ROOT,check,report,proposal,sha,up,down,math,json,LONG,to_float,provenance,read
from correlated import simulate,verify,start_bound,advance,GRID
from majorants import G,H,K,U,V,EB,DB
from integrated import charge,constants,parameters
from collect import digests,both
import argparse

RGRID=10**36
CAPGRID=10**42

def scenarios():
    cases=[
        ('million_point',10**6,4,10**9,R('6e-39'),R('8e-18'),False),
        ('million_mean',10**6,4,10**9,R('8e-42'),R('6e-19'),True),
        ('million_tighter_frame',10**6,2,8*10**8,R('8e-42'),R('6e-19'),True),
        ('million_wider_frame',10**6,6,2*10**9,R('8e-42'),R('6e-19'),True),
        ('ten_million',10**7,4,2*10**9,R('8e-42'),R('6e-19'),True),
        ('ten_million_wider_frame',10**7,6,5*10**9,R('8e-42'),R('6e-19'),True)]
    for name,T,B,C,E,D,mean in cases:
        yield dict(name=name,years=T,B=B,C=C,sup_E=EB if mean else E,
                   sup_D=DB if mean else D,E=E,D=D,G=G,Q=R(80),mean=mean)

def max_start(v,T,cap):
    """Sufficient incoming bound for one hypothetical interval of T years."""
    B,C=R(v['B']),R(v['C'])
    p,q=constants(v,B)
    k=32*T*C/v['G']
    a=k*(v['E']+64*U+v['Q']*q*q)
    b=k*(v['D']+64*K*V+2*v['Q']*p*q)
    c=k*v['Q']*p*p
    if b>=1:return
    # Maximum of y - cost(y) up to the cap required by the next interval.
    y=down(min(cap,(1-b)/(2*c)),CAPGRID)
    initial=down(y-(a+b*y+c*y*y),CAPGRID)
    if initial<=0:return
    check(y<=cap and initial+charge(v,32*T,B,C,y)<=y,'one interval')
    return initial,y

def backward(v,t,years_per_row):
    check(0<=t<v['years'] and years_per_row>0,'horizon')
    B,C=R(v['B']),R(v['C'])
    p,q=constants(v,B)
    cap=R('1e-15')/B
    path=[];end=v['years']
    while end>t:
        start=max(t,end-years_per_row)
        pair=max_start(v,end-start,cap)
        if pair is None:return
        first,y=pair
        path.append([start,end,int(first*CAPGRID),int(y*CAPGRID)])
        cap=first;end=start
    path.reverse()
    # Independently re-evaluate the exact physical budget in increasing time.
    verify_future(v,t,path)
    return path

def verify_future(v,t,path):
    B,C=R(v['B']),R(v['C'])
    p,q=constants(v,B)
    check(B>=1 and C>=1 and v['E']<=v['sup_E']<=R('1e-4') and
          v['D']<=v['sup_D'] and v['D']>0 and v['E']>0,'bounds')
    prev=R(0)
    for start,end,a,b in path:
        x=R(a,CAPGRID);y=R(b,CAPGRID)
        check(t==start<end<=v['years'] and prev<=x<=y,'successive allowances')
        check(0<y and B*y<=R('1e-15') and p*y+q<R('1e-12'),'frame and position')
        # Re-evaluate without the expansion of the quadratic function.
        check(x+charge(v,32*(end-start),B,C,y)<=y,'forward charge')
        prev=y;t=end
    check(t==v['years'],'target')

def describe(groups,ops,op,v,t,B0,C0,step):
    short=backward(v,t,v['years']-t)
    table=backward(v,t,step)
    ans=dict(assume=v,through=t,starting_frame_within=B0<=v['B'] and C0<=v['C'],
             single_allowance=R(short[0][2],CAPGRID) if short else None,
             rows=table or [],step_years=step)
    if table is None:
        ans['result']='no positive starting allowance found'
        return ans
    start=R(table[0][2],CAPGRID)
    ans['start_allowance']=start
    def trial(d,final=False):
        rho=R(d,RGRID)
        seq=simulate(groups,ops,rho)
        if seq is None:return
        bound=R(seq[-1][-1],GRID)-ops[-1]['matrix']*(rho+U)
        x,y=start_bound(op,rho+U,bound)
        if final:
            cert=verify(groups,ops,rho,seq)
            check(cert['remainder']==bound and x+y<=start,'changed starting bound')
            return dict(rho=rho,before=cert['terminal'],after=x+y,linear=x,remainder=y,
                        entry_fraction=up((x+y)/start,10**10))
        return x+y<=start
    if not ans['starting_frame_within']:
        ans['result']='first frame exceeds the proposed bound'
    elif not trial(0):
        ans['result']='allowance exceeded at zero physical radius'
    else:
        lo,hi=0,1
        while trial(hi):lo,hi=hi,hi*16
        while hi>lo+1:
            mid=(lo+hi)//2
            if trial(mid):lo=mid
            else:hi=mid
        ans['sufficient']=trial(lo,True)
        ans['decimal_power']=trial(10**(len(str(lo))-1) if lo else 0,True)
        ans['result']='sufficient conditional on all future tests'
    return ans

def forecast(paths,prefix,production,step,frame,keep):
    paths=[p.resolve() for p in paths]
    r,raw,groups,ops,end,Q=report(paths,prefix,0,'mean',production)
    t=r['years']
    earlier=any(not g[0]['identical'] for g in groups)
    if keep or earlier:
        F,C=groups[-1][3][-1]['B'],groups[-1][3][-1]['C']
        new=end
        k=dict(identical=True,factor=R(1),year=t,B=F,C=C)
    else:
        new,k=proposal(end,frame.resolve())
        raw.append(frame.resolve())
    _,op=advance(new,end,Q)
    op['factor']=k['factor']
    tests=[describe(groups,ops,op,v,t,k['B'],k['C'],step) for v in scenarios() if v['years']>t]
    evidence=[dict(begin=g[4]['start'],through=g[4]['through'],comparison=g[1],join=g[0]) for g in groups]
    return dict(status='Future estimates only. Each remaining step, frame and coverage test is required.',
        files=r['files'],through=t,production=production,actual=evidence,grid=CAPGRID,
        continuation=k,linear=op,forecasts=tests),raw

def run(paths,dst,prefix=False,production=False,step=25000,frame=LONG,keep=False):
    dst.mkdir(parents=True,exist_ok=False);(dst/'exact').mkdir()
    v,raw=forecast(paths,prefix,production,step,frame,keep)
    both(dst,'forecast',v)
    summaries=[]
    for z in v['forecasts']:
        d={k:a for k,a in z.items() if k!='rows'}
        d['row_count']=len(z['rows'])
        summaries.append(d)
    s={**v,'forecasts':summaries}
    both(dst,'summary',s)
    digest=[*raw,Path(__file__).resolve(),ROOT/'continuation/chain.py',ROOT/'inputs/model.json',
            ROOT/'inputs/frame.txt',*sorted((ROOT/'validate').glob('*.py')),ROOT/'src/model.py']
    digests([p.resolve() for p in digest],dst/'inputs.sha256')
    digests([p for p in dst.rglob('*') if p.is_file()],dst/'outputs.sha256')
    from chain import check_manifest
    check_manifest(dst/'inputs.sha256');check_manifest(dst/'outputs.sha256')
    print(v['status'])
    for z in summaries:
        print(z['assume']['name'],z['row_count'],z['result'],
              to_float(z.get('sufficient',{}).get('rho')),
              to_float(z.get('decimal_power',{}).get('entry_fraction')))

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path)
    p=a.add_mutually_exclusive_group()
    p.add_argument('--prefix',action='store_true')
    p.add_argument('--production',action='store_true')
    a.add_argument('--out',type=Path,required=True)
    a.add_argument('--step',type=int,default=25000)
    a.add_argument('--frame',type=Path,default=LONG)
    a.add_argument('--keep',action='store_true',help='retain current basis even before the first change')
    o=a.parse_args()
    run(o.paths,o.out,o.prefix,o.production,o.step,o.frame,o.keep)
