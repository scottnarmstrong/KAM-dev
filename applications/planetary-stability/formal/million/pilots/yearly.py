"""Verify annual samples, with one compiled decision per elapsed year.

The first decision also checks time zero. The exported theorems make claims
about exact dyadic coordinates in the numerical table. They supply a real
scaling test of Lean imports and the list of private assumptions.
"""
from pathlib import Path
import argparse, sys, os, json, re, tempfile, time
from pilots import engine, PROJECT, HERE
from tabulate import Record, encode
import anniversaries as annual
from anniversaries import mark, combined, chunks, controls


def source(mod,start,stop,counts):
    statements,parts,names=[],[],[]
    n=stop-start
    for i,w in chunks(start,stop,100):
        def arg(j,k):
            return f'rows {start} {j} {k} {mark(counts[start+j])} {mark(counts[start+j+k])}'
        calls=[]
        for j,k in chunks(start+i,start+i+w,1):
            names.append((i,len(calls)+1))
            calls.append(f'(batch {arg(i+j,k)} (by native_decide))')
        label='interval'+str(i)
        statements.append(f'private theorem {label} : Part {arg(i,w)} := {combined(calls,"pair")}')
        parts.append(label)
    pre='\n'.join(statements)
    return f'''module
public import Anniversaries
public meta import Anniversaries
public section
namespace {mod}
open SS9L.Anniversaries
set_option Elab.async false

@[expose] def input : ByteArray := (include_str "s0").toUTF8
@[expose] def rows := read input

{pre}

theorem valid : Run rows {start} {n} {mark(counts[start])} {mark(counts[stop])} :=
  {combined(parts,'pair')}

#print axioms valid
end {mod}
end
''',names


def master(blocks,total):
    name,text,targets=annual.master(blocks,total)
    # Match the two declarations audited in the production physical proof.
    text=text.replace('#print axioms at_year\n','').replace('#print axioms changes\n','')
    return name,text,[targets[0],targets[2]]


def verifier(z,decisions):
    """Check all private names twice, in their own file and after import."""
    b=z.b
    def audit(log,targets,labels,local=False):
        z.need(len(set(labels))==len(labels)>0 and (not local or len(labels)==1),'proof list')
        expected=set(b.STANDARD)
        for mod in labels:
            prefix='' if local else f'_private.{mod}.0.{mod}.'
            for i,j in decisions[mod]:
                key=prefix+f'interval{i}._native.native_decide.ax_{j}'
                z.need(key not in expected,'repeated decision')
                expected.add(key)
        cursor=0
        actual=[]
        for m in re.finditer(r"'([.\w]+)' depends on axioms:\s*\[([^\]]*)\]",log):
            z.need(not log[cursor:m.start()].strip(),'unexpected compiler output')
            actual.append(m[1])
            names=[k.strip() for k in m[2].split(',')]
            z.need(len(names)==len(expected) and set(names)==expected,
                   'incorrect compiled assumptions '+m[1])
            cursor=m.end()
        z.need(actual==list(targets) and not log[cursor:].strip(),'missing targets or extra output')
    return audit


def run(a):
    import numpy as np
    import importlib.util
    directory=PROJECT/'million/collocation'
    sys.path.insert(0,str(directory))
    spec=importlib.util.spec_from_file_location('direct_review',directory/'review.py')
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    src,table,_,_,events=module.load(a.run)
    z=engine(a.engine)
    who=dict(driver_sha=z.sha(Path(__file__)),parts=z.sha(HERE/'anniversaries.py'),
             common=z.sha(HERE/'Tabulated.lean'),
             records=len(table),source=z.sha(a.run/'result.json'),years=src['years'],
             annual=z.sha(a.run/'annual.f64'),width=1,group=a.group)
    z.need(who['years']+1==len(table) and 100<=a.group<=5000,'wrong coverage or grouping')
    base=Record(z,a.out/'words',{},a.audit)
    t=Record(z,a.out/'proofs',who,a.audit,'Anniversaries')
    b=t.b
    decisions={}
    b.check_log=verifier(z,decisions)
    z.need(a.limit is None or (not a.audit and 0<a.limit<=src['years']),'bad partial test')
    if a.controls:
        decisions['A']=[(0,1)]
        controls(z,t,table[0])
        del decisions['A']
    # Numerical candidates only. Exact signs and counts are checked in Lean.
    q=table[:,22:28].astype(np.longdouble).reshape(-1,2,3)
    r2=(q*q).sum(axis=2)
    order=r2[:,1]>r2[:,0]
    z.need(order[0] and np.array_equal(order,
           (np.searchsorted(events[:,0],table[:,0],side='right')%2)==0),'order mismatch')
    counts=np.r_[0,0,np.cumsum(order[1:]!=order[:-1])]
    total=int(counts[-1])
    years=np.floor_divide(events[:,0].astype(int)-1,256)
    n=np.bincount(years,minlength=src['years'])
    z.need(np.count_nonzero(n%2)==total,'bad predicted number of annual switches')
    repeated={str(k):int(n[k]) for k in np.flatnonzero(n>1)}
    groups=[]
    for first in range(0,src['years'],a.group):
        if a.limit is not None and first>=a.limit:return
        start=first+int(first>0)
        stop=min(len(table),first+a.group+1)
        data=encode(table[start:stop].tobytes())
        mod=f'YearsFrom{start}Through{stop-1}'
        text,private=source(mod,start,stop,counts)
        decisions[mod]=private
        record=t.check_module(mod,text,[mod+'.valid'],[mod],True,
                          lambda d:(d/'s0').write_bytes(data))
        z.need((t.root/mod/'s0').read_bytes()==data,'incorrect source words '+mod)
        groups.append((mod,stop-start))
        if not a.audit:print(mod,len(private),record['stats'],flush=True)
    count=sum(map(len,decisions.values()))
    z.need(sum(r for k,r in groups)==len(table) and len(groups)==len(decisions) and
           count==src['years'],'incorrect sum')
    name,text,targets=master(groups,total)
    labels=list(decisions)
    rec=t.check_module(name,text,targets,labels,False,None)
    check=f'''module
import {name}
open SS9L
example (i : Nat) (h : i < {len(table)}) : Anniversaries.Safe (Yearly.rows i) i :=
  Yearly.at_year i h
example : Anniversaries.scan Yearly.rows 0 (true,0) {len(table)} = {mark(total)} :=
  Yearly.changes
'''+''.join('#print axioms '+q+'\n' for q in targets)
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(t.lean,Path(work),'ImportAnnual',check,t.arts,False)
        b.check_log(log,targets,labels)
    record=dict(type='discrete binary64 coordinates, no differential equation claim',
                manifest=z.sha(t.root/'manifest.json'),engine=z.pin.verify(),
                targets=targets,native_groups=count,sign_changes=total,tick_changes=len(events),
                event_bins_with_repeats=repeated,
                modules={m:z.sha(f) for m,f in t.arts.items()},audit=b.digest(log.encode()),**who)
    f=a.out/'summary.json'
    if f.exists() or a.audit:
        z.need(json.loads(f.read_bytes())==record,'changed result')
    else:b.dump(f,record)
    print(dict(years=src['years'],records=len(table),annual_changes=total,tick_changes=len(events),
               repeated=repeated,decisions=count,cpu=round(b.usage()-base.start,3),
               wall=round(time.monotonic()-base.wall,3),join=rec['stats'],read=stats,audit=a.audit),
               flush=True)


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('run',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--limit',type=int,help='build only groups that start before this exclusive date')
    p.add_argument('--group',type=int,default=2500)
    p.add_argument('--audit',action='store_true')
    p.add_argument('--controls',action='store_true')
    run(p.parse_args())
