"""Reproduce the most demanding accepted proposals and measure the slack.

All starts are scanned with exact integer row sums and dyadic reciprocals.
Forces and Jacobians are checked a second time on the indicated subset by
a diagnostic Lean program against the same compiled evaluator as the proofs.
"""
import argparse,json,sys,math,types
from fractions import Fraction as Q
from pathlib import Path
import pilots as p

sys.path.insert(0,str(p.PROJECT/'src'))
from model import M,NAMES

STANDARD=[387,723,1000,1524,5203,9553,19220,30115,39485]


def opening(z,f):
    data=f.read_bytes()
    base=16+54*24
    z.need(len(data)==base+16*54**2,'length of checkpoint')
    def word(i,w):return int.from_bytes(data[i:i+w],'little',signed=True)
    state=[word(i,24) for i in range(16,base,24)]
    frame=[word(i,16) for i in range(base,len(data),16)]
    B=max(sum(abs(t) for t in frame[54*i:54*i+54]) for i in range(54))
    z.need(B*100<=220*2**96,'forward row sum')
    ratios,rs=[],[]
    def ss(j):return sum(state[j+a]**2 for a in range(3))
    for k,target in enumerate(STANDARD):
        s2=ss(3*k)
        b=math.isqrt(2**432//s2)
        r=Q(b,2**56)
        err=Q(s2,2**320)*r*r-1
        e=2*r-Q(ss(27+3*k),2**310)/(M[0]+M[k+1])
        actual=e*target
        z.need(0<r<=4 and abs(err)*10**14<=1 and 980<=actual<=1020,'axis at '+str(f))
        ratios.append(abs(actual-1000)/20)
        rs.append(abs(err)*10**14)
    z.need(max(map(abs,state[27:]))<=2**161,'velocity component at entry')
    out={'frame':Q(B*100,220*2**96),'reciprocal_error':max(rs)}
    out.update(('axis_'+NAMES[k+1],r) for k,r in enumerate(ratios))
    return out


def accepted(z,a):
    test=a.proofs
    plan=json.loads((test/'manifest.json').read_bytes())
    summary=json.loads((test/'summary.json').read_bytes())
    z.need(plan['engine']==z.pin.verify()==summary['engine'] and
           summary['manifest']==z.sha(test/'manifest.json'),'test identity')
    first,rest,coverage=p.collect(z,a)
    opts=dict(group=plan['group'],points=list(map(p.key,first+rest)),coverage=coverage)
    t=p.Trials(z,test,opts,True,False)
    groups=[p.batch(t,first,plan['group'],'RegularTrials',True)]
    if rest:groups.append(p.batch(t,rest,plan['group'],'EventTrials',False))
    z.need(summary['groups']==groups and summary['reimport']==p.confirm(t,groups),
           'proof audit did not reproduce')
    rows=[]
    for group in groups:
        for m in group['modules']:
            rows+=json.loads((test/(m+'.json')).read_bytes())['points']
    return list(zip(rows,first+rest,strict=True))


def select(z,a,alltests):
    import numpy as np
    # Rank sampled inverse norms for diagnostics only. Every proposal still
    # has its inverse, product and norm checked in integer arithmetic by Lean.
    inverse=[]
    best={}
    chosen=set()
    by_tick={r['lo']:(r,f) for r,f in alltests}
    z.need(len(by_tick)==len(alltests),'duplicate date')
    if a.points:
        doc=json.loads((a.points/'cases.json').read_text())
        for row in doc['rows']:
            if any(k.startswith('global') for k,v in row['labels']):chosen.add(row['tick'])
    chosen.update([min(by_tick),max(by_tick)])
    if a.every:chosen.update(by_tick)
    for r,f in alltests:
        t=r['lo']
        if r['count']>1 or not r['trim'] or t%(25000*128)==0:chosen.add(t)
        raw=f.read_bytes()[16+24*54:]
        frame=np.fromiter((int.from_bytes(raw[i:i+16],'little',signed=True)
                           for i in range(0,len(raw),16)),dtype=float).reshape(54,54)*2.**-96
        value=float(np.linalg.norm(np.linalg.inv(frame),np.inf))
        z.need(math.isfinite(value),'unusable frame')
        inverse.append((value,t))
        for k,x in opening(z,f).items():
            if k not in best or x>best[k][0]:best[k]=x,t
    for v,t in best.values():chosen.add(t)
    inverse.sort(reverse=True)
    chosen.update(t for _,t in inverse[:8])
    info={k:dict(fraction=float(v),exact=str(v),year=t/128) for k,(v,t) in best.items()}
    info["numerical_inverse"] = dict(fraction=inverse[0][0]/649995000,year=inverse[0][1]/128)
    return info,[by_tick[t] for t in sorted(chosen)]


def main(a):
    z=p.engine(a.engine)
    import margins
    alltests=accepted(z,a)
    info,files=select(z,a,alltests)
    print('start tests',len(alltests),'detailed files',len(files),flush=True)
    api=types.SimpleNamespace(b=z.b,sha=z.sha,need=z.need,
            data_row=lambda f,d,t: (z.data_row(f,d,t) if p.clock(f)<z.LIMIT
                                     else p.proposal(z,f,t)[::2]))
    margins.report(api,files,a.out,a.group)
    plan=dict(engine=z.pin.verify(),driver=z.sha(Path(__file__)),
              summary=z.sha(a.proofs/'summary.json'),cases=len(alltests),
              tested_start_ratios=info,every=a.every,
              stress=[r for r,f in files],report=z.sha(a.out/'summary.json'))
    z.b.dump(a.out/'selection.json',plan)
    print('worst initial energy test',max((v['fraction'],k,v['year']) for k,v in info.items()
                                        if k.startswith('axis_')))


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('engine',type=Path)
    args.add_argument('proofs',type=Path)
    args.add_argument('out',type=Path)
    args.add_argument('--annual',type=int)
    args.add_argument('--inputs',type=Path)
    args.add_argument('--start',type=int,default=0)
    args.add_argument('--points',type=Path)
    args.add_argument('--every',action='store_true')
    args.add_argument('--group',type=int,choices=range(1,65),default=32)
    main(args.parse_args())
