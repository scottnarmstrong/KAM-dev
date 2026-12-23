"""Attach the exact radial census to the annual integration conditions.

The resulting implications are about continuous inertial solutions. Their
two paths and the change of frame must still be supplied. Only the numerical
annual table and the analytic argument are discharged here.
"""
import argparse, json, os, re, tempfile
from pathlib import Path
from census import RULES,name
from pilots import engine, HERE, publish
from tabulate import Record

EXTRA=('YearNodes','YearPaths','YearResult','YearSeries')


def dependencies(z,proofs):
    """Match the audited table and import the same public objects."""
    s=json.loads((proofs/'summary.json').read_bytes())
    z.need(s['engine']==z.pin.verify() and s['driver_sha']==z.sha(HERE/'census.py'),
           'different census')
    z.need(len(s['manifests'])==len(RULES),'number of census manifests')
    paths=[]
    for rule,expected in zip(RULES,s['manifests']):
        folder=proofs/('proofs' if rule==RULES[-1] else rule)
        z.need(z.sha(folder/'manifest.json')==expected,'changed rule setup')
        r=folder/'rules'
        z.need(z.sha(r/(rule+'.lean'))==s['rules_sha'][rule]==z.sha(HERE/(rule+'.lean')),
               'changed rule '+rule)
        z.need({p.name:z.sha(p) for p in r.iterdir() if p.name!='index.json'}==
               json.loads((r/'index.json').read_bytes()),'changed product '+rule)
        paths.append(str(r.resolve()))
    prev=z.b.lean_path
    z.b.lean_path=lambda:os.pathsep.join(paths+[prev()])
    root=proofs/'proofs'
    n,group=s['years'],s['group']
    labels=[name(k,min(group,n-k)) for k in range(0,n,group)]
    arts={m:root/m/(m+'.olean') for m in labels+['RadialTable']}
    z.need(s['modules']=={m:z.sha(f) for m,f in arts.items()},'different compiled census')
    return s,labels,arts


def implication(n,c):
    mod='FullCensus'
    if n==1000000 and c==4212:
        params='''{a b d e : Node}
    (l : Interval RadialTable.rows 0 150000 a b)
    (r : Interval RadialTable.rows 150000 850000 d e) (j : Interface a b d)'''
        proof='SS9L.Census.actual RadialTable.verified l r j'
        args='l r j'
    elif 0<n<=150000:
        params=f'''{{a b : Node}}
    (l : Interval RadialTable.rows 0 {n} a b)'''
        proof='(initial_history l).early RadialTable.verified (by decide)'
        args='l'
    else:
        raise ValueError('unsupported span')
    src=f'''module
public import YearSeries
public import RadialTable

public section
noncomputable section
namespace {mod}
open SS9 SS9L SS9L.Census
open SS9.Wide (Node)

theorem nearby {params}
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Outcome x₀ {n} {c} :=
  {proof} x₀ box

theorem epoch {params} :
    Outcome initial {n} {c} :=
  nearby {args} initial (by simp)

#print axioms nearby
#print axioms epoch
end {mod}
end
end
'''
    check=f'''module
import {mod}
open SS9 SS9L SS9L.Census
open SS9.Wide (Node)
example {params} (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Outcome x₀ {n} {c} := {mod}.nearby {args} x₀ box
example {params} : Outcome initial {n} {c} := {mod}.epoch {args}
#print axioms {mod}.nearby
#print axioms {mod}.epoch
'''
    return mod,src,check,[mod+'.nearby',mod+'.epoch']


def record(t,artifacts,labels,mod,src,check,targets):
    """Build without the native evaluator and repeat the import in isolation."""
    dest=t.root/mod
    b=t.b
    if not t.verify and not dest.exists():
        with publish(dest) as d:
            log,stats=b.compile_module(t.lean,d,mod,src,artifacts,False)
            b.check_log(log,targets,labels)
            (d/'setup.json').unlink()
            b.dump(d/'index.json',{p.name:b.sha(p) for p in d.iterdir()})
            print(mod,stats,flush=True)
    t.need((dest/(mod+'.lean')).read_text()==src and
           {p.name:b.sha(p) for p in dest.iterdir() if p.name!='index.json'}==
           json.loads((dest/'index.json').read_bytes()),'different result '+mod)
    b.check_log((dest/(mod+'.log')).read_text(),targets,labels)
    inputs={**artifacts,mod:dest/(mod+'.olean')}
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(t.lean,Path(work),'Import'+mod,check,inputs,False)
        b.check_log(log,targets,labels)
    print('Independent import',mod,stats,flush=True)
    return dict(result=b.sha(inputs[mod]),audit=b.digest(log.encode()))


def run(a):
    z=engine(a.engine)
    s,labels,arts=dependencies(z,a.proofs)
    who=dict(census=z.sha(a.proofs/'summary.json'),driver_sha=z.sha(Path(__file__)),
             rules_sha={m:z.sha(HERE/(m+'.lean')) for m in EXTRA})
    for rule in EXTRA:t=Record(z,a.out/rule,who,a.audit,rule)
    n,c=s['years'],s['crossings']
    mod,src,check,targets=implication(n,c)
    info=record(t,arts,labels,mod,src,check,targets)
    report=dict(type='conditional on annual paths and the change of basis for a long integration',
                **who,**info,targets=targets,engine=z.pin.verify(),years=n,crossings=c,
                decisions=len(labels))
    dest=a.out/'summary.json'
    if a.audit or dest.exists():z.need(report==json.loads(dest.read_bytes()),'changed result')
    else:z.b.dump(dest,report)
    print('Annual path implication',n,c,targets,len(labels),'checked decisions',flush=True)


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('proofs',type=Path,help='output folder from census.py')
    p.add_argument('out',type=Path)
    p.add_argument('--audit',action='store_true')
    run(p.parse_args())
