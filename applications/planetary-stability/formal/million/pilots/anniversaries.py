"""Audit annual numerical states and the aggregation of compiled decisions.

All decoded coordinates must have exact 160-bit dyadic representations.
No differential equations are checked here. The kernel proves the logic
of joining adjacent groups and the data are evaluated by native_decide.
"""
from pathlib import Path
import argparse, sys, os, json, re, tempfile, time
from pilots import engine, PROJECT, HERE
from tabulate import Record, encode

def combined(w,op):
    if len(w)==1:return w[0]
    middle=len(w)//2
    return '('+op+' '+combined(w[:middle],op)+' '+combined(w[middle:],op)+')'


def mark(p):
    flag='true' if p%2==0 else 'false'
    return f'({flag},{p})'


def chunks(start,stop,width):
    # Include the initial observation in the first interval.
    k=start
    while k<stop:
        j=min(k+width+(k==0),stop)
        yield k-start,j-k
        k=j


def source(mod,start,stop,width,counts):
    exprs,names,proof=[],[],[]
    n=stop-start
    for i,w in chunks(start,stop,width):
        first,last=counts[start+i],counts[start+i+w]
        section=f'rows {start} {i} {w} {mark(first)} {mark(last)}'
        exprs.append(f'private theorem passed{i} : group {section} = true := by native_decide')
        proof.append(f'(batch {section} passed{i})')
        names.append(i)
    pre='\n'.join(exprs)
    term=combined(proof,'pair')
    return f'''module
public import Anniversaries
public meta import Anniversaries
public section
namespace {mod}
open SS9L.Anniversaries
@[expose] def input : ByteArray := (include_str "s0").toUTF8
@[expose] def rows := read input
{pre}

theorem valid : Run rows {start} {n} {mark(counts[start])} {mark(counts[stop])} :=
  {term}

#print axioms valid
end {mod}
end
''',names


def aggregate(blocks):
    if len(blocks)==1:
        key,n=blocks[0]
        return key+'.rows',key+'.valid',n
    middle=len(blocks)//2
    a,l,m=aggregate(blocks[:middle])
    b,r,n=aggregate(blocks[middle:])
    return f'(stack {a} {b} {m})',f'(join {l} {r})',m+n


def master(blocks,total):
    name='Yearly'
    a,p,n=aggregate(blocks)
    imports=''.join('public import '+m+'\n' for m,k in blocks)
    statement=f'''module
{imports}
public section
namespace {name}
open SS9L SS9L.Anniversaries
open SS9L.Recorded (Table stack)
@[expose] def rows : Table := {a}

theorem verified : Run rows 0 {n} (true,0) {mark(total)} :=
  {p}

theorem at_year (i : Nat) (hi : i < {n}) : Safe (rows i) i := by
  simpa only [Nat.zero_add] using verified.rows i (Nat.zero_le i) (by omega)

theorem energy (i : Nat) (hi : i < {n}) :
    AxisRead.test (assemble (rows i)) = true := (at_year i hi).test

theorem changes : Anniversaries.scan rows 0 (true,0) {n} = {mark(total)} :=
  verified.counted

#print axioms verified
#print axioms at_year
#print axioms energy
#print axioms changes
end {name}
end
'''
    return name,statement,[name+'.'+s for s in ('verified','at_year','energy','changes')]


def verifier(z,decisions):
    """Check all private names twice, in their own file and after import."""
    b=z.b
    def audit(log,targets,labels,local=False):
        z.need(len(set(labels))==len(labels)>0 and (not local or len(labels)==1),'proof list')
        expected=set(b.STANDARD)
        for mod in labels:
            prefix='' if local else f'_private.{mod}.0.{mod}.'
            for i in decisions[mod]:
                key=prefix+f'passed{i}.'+b.SUFFIX.split('.',1)[1]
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


def controls(z,t,point):
    from struct import pack
    base=point.tobytes()
    data=[base]
    for k,x in [(0,1.0),(1,3.),(1,2.**-200),(1,float('nan')),(24,120.),(51,2.),(32,-2.)]:
        data.append(base[:k*8]+pack('<d',x)+base[(k+1)*8:])
    # Two equal planet positions, exact exchange of Neptune and Pluto,
    # and a reversal of all velocities.
    r=point.copy()
    r[1:4]=point[4:7]
    data.append(r.tobytes())
    r=point.copy()
    r[22:25]=point[25:28]
    r[25:28]=point[22:25]
    data.append(r.tobytes())
    r=point.copy()
    r[28:]*=-1
    data.append(r.tobytes())
    terms=[]
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        for j,s in enumerate(data):
            (d/f's{j}').write_bytes(encode(s))
            terms.append(('! ' if j else '')+f'group (read (include_str "s{j}").toUTF8) 0 0 1 (true,0) (true,0)')
        terms.extend(['! group (read (include_str "s0").toUTF8) 0 0 1 (true,0) (true,1)',
                      '! group (read (include_str "s0").toUTF8) 0 0 1 (true,0) (false,0)'])
        checks=' &&\n    '.join('('+s+')' for s in terms)
        src=f'''module
import Anniversaries
meta import Anniversaries
open SS9L.Anniversaries
example : ({checks}) = true := by native_decide
'''
        msg,stats=t.b.compile_module(t.lean,d,'AnnualTests',src,{},True)
        z.need(not msg.strip(),'test diagnostics '+msg[:180])
        print('controls',len(terms),stats,flush=True)
    def expect_failure(log,targets,labels,local):
        try:t.b.check_log(log,targets,labels,local)
        except ValueError:return
        raise RuntimeError('invalid report accepted')
    expect_failure("'bad' depends on axioms: [propext]",['bad'],['A'],True)
    expect_failure("'bad' depends on axioms: [propext, Classical.choice, Quot.sound]",
                   ['bad'],['A'],False)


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
    who=dict(driver_sha=z.sha(Path(__file__)),common=z.sha(HERE/'Tabulated.lean'),
             records=len(table),source=z.sha(a.run/'result.json'),years=src['years'],
             annual=z.sha(a.run/'annual.f64'),width=a.width,group=a.group)
    z.need(who['years']+1==len(table) and 1<=a.width<=100 and a.width<=a.group<=5000 and
           a.group%a.width==0,'wrong coverage or grouping')
    base=Record(z,a.out/'words',{},a.audit)
    t=Record(z,a.out/'proofs',who,a.audit,'Anniversaries')
    b=t.b
    decisions={}
    b.check_log=verifier(z,decisions)
    if a.controls:
        decisions['A']=[0]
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
        start=first+int(first>0)
        stop=min(len(table),first+a.group+1)
        data=encode(table[start:stop].tobytes())
        mod=f'AnnualFrom{start}Through{stop-1}'
        text,private=source(mod,start,stop,a.width,counts)
        decisions[mod]=private
        record=t.check_module(mod,text,[mod+'.valid'],[mod],True,
                          lambda d:(d/'s0').write_bytes(data))
        z.need((t.root/mod/'s0').read_bytes()==data,'incorrect source words '+mod)
        groups.append((mod,stop-start))
        if not a.audit:print(mod,len(private),record['stats'],flush=True)
    count=sum(map(len,decisions.values()))
    z.need(sum(r for k,r in groups)==len(table) and len(groups)==len(decisions) and
           count==(src['years']+a.width-1)//a.width,'incorrect sum')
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
        log,stats=b.compile_module(t.lean,Path(work),'ReadAnnual',check,t.arts,False)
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
    p.add_argument('--width',type=int,default=20)
    p.add_argument('--group',type=int,default=2500)
    p.add_argument('--audit',action='store_true')
    p.add_argument('--controls',action='store_true')
    run(p.parse_args())
