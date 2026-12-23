"""Prove agreement tests for the two numerical ten-body records in Lean.

These tests concern exact rational interpretations of reported values.
There is no error estimate for either numerical integration.
"""
import argparse, hashlib, importlib.util, json, math, os, sys, tempfile, time
from pathlib import Path
import numpy as np
from pilots import engine, PROJECT, HERE
from tabulate import Record, encode

START=150000
SPLIT=1128
END=1000000


def load(z,a):
    first,second,year,stop=a.direct,a.survey,a.year,a.stop
    need=z.need
    need(200000<=year<=stop<=END and year%50000==stop%250==0,'unrecognized dates')
    need(1<=a.group<=4000,'bad group size')
    who=dict(generator=z.sha(Path(__file__)),common=z.sha(HERE/'Tabulated.lean'),
             group=a.group,start=START,stop=stop,year=year,
             direct_settings=z.sha(first/'start.json'),survey_settings=z.sha(second/'start.json'))
    def mat(path,k,n):
        return np.memmap(path,mode='r',dtype='<f8',shape=(n,k))
    def digest(x):return hashlib.sha256(x.tobytes()).hexdigest()
    if stop==END:
        sys.path[0:0]=[str(PROJECT/'million/collocation'),str(PROJECT/'million')]
        spec=importlib.util.spec_from_file_location('direct_review',PROJECT/'million/collocation/review.py')
        review=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(review)
        from geometry import audit
        src,annual,_,_,one=review.load(first)
        (meta,two,_,_,_),(_,_,other,_,_)=audit(second)
        need(src['years']==meta['through']==stop and src['frequency']==256 and
             meta['start']==START and meta['frequency']==128,'wrong completed runs')
        who.update(direct=z.sha(first/'result.json'),survey=z.sha(second/'result.json'))
    else:
        def events(path,series,k,n):
            total=int(mat(path/series,k,n)[:,1].sum())
            return mat(path/('events.f64' if k==298 else 'switches.f64'),3,total)
        annual=mat(first/'annual.f64',55,stop+1)
        two=mat(second/'orbit.f64',55,(stop-START)//5+1)
        one=events(first,'extrema.f64',298,stop//25)
        other=events(second,'ranges.f64',258,(stop-START)//25)
    common=annual[START::5]
    need(len(common)==len(two)==(stop-START)//5+1 and len(one)==SPLIT+len(other),'record sizes')
    # Exact signs and annual brackets from the independent interval run.
    path=PROJECT/'reports'/f'radial-{year}-full.json'
    links={file:h for h,file in (row.split('  ',1) for row in
           (PROJECT/'SHA256SUMS').read_text().splitlines())}
    need(links[str(path.relative_to(PROJECT))]==z.sha(path),'changed radial comparison')
    doc=json.loads(path.read_bytes())
    count=len(doc['changes'])
    need(doc['model']=='SS9-1969' and doc['years']==year and doc['transverse_roots']==count and
         SPLIT<count<=len(one) and not doc['unresolved_intervals'],'annual comparison')
    events=np.zeros((len(one),8),dtype='<f8')
    events[:,:3]=one
    events[SPLIT:,3:6]=other
    events[:count,6:]=doc['changes']
    # Preserve the three records exactly, including their signs and zeroes.
    need(events[:,:3].tobytes()==one.tobytes() and events[SPLIT:,3:6].tobytes()==other.tobytes()
         and events[:count,6:].tolist()==doc['changes'],'event record conversion')
    who.update(comparison=z.sha(path),sampled_direct=digest(common),sampled_survey=digest(two),
               direct_changes=digest(one),survey_changes=digest(other),count=count,n=len(one))
    diff=abs(common[:,1:]-two[:,1:])
    def tolerance(x,scale):
        i,j=map(int,np.unravel_index(x.argmax(),x.shape))
        value=float(scale*x[i,j])
        return (math.ceil(value*10**12)+1,dict(year=START+5*i,component=j,value=value))
    p,u=tolerance(diff[:,:27],1)
    v,w=tolerance(diff[:,27:],32)
    who.update(p=p,v=v,position=u,velocity=w,observations=len(common))
    return common,two,events,who


def sign_source(y,stop,count,n):
    name='OrderComparison'
    goals=['checked','times','years']
    show='\n'.join('#print axioms '+q for q in goals)
    return name,f'''module
public import Agreement
public meta import Agreement
public section
namespace {name}
open SS9L.Agreement
@[expose] def input : ByteArray := (include_str "s0").toUTF8
@[expose] def rows := read input 8
private theorem passed : sequence input {y} {stop} {count} {n} = true := by native_decide
theorem checked : Reversals rows {y} {stop} {count} {n} := changed passed
theorem times (i : Nat) (lo : 1128 ≤ i) (hi : i < {n}) : nested (rows i) i :=
  checked.overlap i lo hi
theorem years (i : Nat) (hi : i < {count}) : annual (rows i) i :=
  checked.archived i hi
{show}
end {name}
end
''',[name+'.'+q for q in goals]


def part(mod,i,n,p,v):
    return f'''module
public import Agreement
public meta import Agreement
public section
namespace {mod}
open SS9L.Agreement
@[expose] def input : ByteArray := (include_str "s0").toUTF8
@[expose] def rows := read input 110
private theorem passed : test input {i} {n} {p} {v} = true := by native_decide
theorem valid : Valid rows {i} {n} {p} {v} := correct passed
#print axioms valid
end {mod}
end
'''


def combine(groups):
    if len(groups)==1:
        name,n=groups[0]
        return name+'.rows',name+'.valid',n
    k=len(groups)//2
    x,a,m=combine(groups[:k])
    y,b,n=combine(groups[k:])
    return f'(stack {x} {y} {m})',f'(Valid.join {a} {b})',m+n


def master(groups,p,v):
    name='StateComparison'
    imports='\n'.join('public import '+m for m,n in groups)
    inputs,proof,n=combine(groups)
    goals=['valid','times','bound']
    show='\n'.join('#print axioms '+k for k in goals)
    return name,f'''module
{imports}
public section
namespace {name}
open SS9L.Agreement
open SS9L.Recorded (Table stack)
@[expose] def rows : Table := {inputs}

theorem valid : Valid rows 0 {n} {p} {v} :=
  {proof}

theorem times (i : Nat) (hi : i < {n}) : date (rows i) i := by
  simpa only [Nat.zero_add] using valid.dates i hi

theorem bound (i k : Nat) (hi : i < {n}) (hk : k < 54) :
    close (rows i) k {p} {v} := valid.bounds i hi k hk
{show}
end {name}
end
''',[name+'.'+q for q in goals]


def controls(t,signals,sample,p,v,year,stop,count):
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        checks=[]
        def add(row,goal,yes):
            key='s'+str(len(checks))
            (d/key).write_bytes(encode(row.tobytes()))
            check=goal.replace('RAW',f'(include_str "{key}").toUTF8')
            checks.append(('' if yes else '! ')+check)
        for i in [0,SPLIT]:
            r=signals[i].copy()
            e=f'decide (event (read RAW 8 0) {i} {year} {stop} {count})'
            add(r,e,True)
            for k,val in [(0,r[0]+.5),(1,0),(2,r[1]),(3,r[3]+3),(4,0 if i else 1),
                          (5,r[4] if i else 1),(6,r[6]+1),(7,-r[7])]:
                q=r.copy()
                q[k]=val
                add(q,e,False)
        s=f'test RAW 0 1 {p} {v}'
        add(sample,s,True)
        for k in (0,1,27,28,54,55,56,82,83,109):
            q=sample.copy();q[k]+=2
            add(q,s,False)
        q=sample.copy();q[32]=float('inf')
        add(q,s,False)
        add(sample,f'test RAW 1 1 {p} {v}',False)
        add(signals[:1],f'sequence RAW {year} {stop} {count} 1',False)
        expr=' &&\n    '.join('('+x+')' for x in checks)
        src=f'''module
import Agreement
meta import Agreement
open SS9L.Agreement
example : ({expr}) = true := by native_decide
'''
        log,stats=t.b.compile_module(t.lean,d,'AgreementTests',src,{},True)
        t.need(not log.strip(),'test diagnostics '+log[:180])
        print('controls',len(checks),stats,flush=True)


def import_check(t,name,target,leaves,example):
    src=f'''module
import {name}
open SS9L.Agreement
{example}
'''+''.join('#print axioms '+q+'\n' for q in target)
    with tempfile.TemporaryDirectory() as work:
        available={m:t.arts[m] for m in set(leaves+[name])}
        log,_=t.b.compile_module(t.lean,Path(work),name+'Audit',src,available,False)
        t.b.check_log(log,target,leaves)
    return t.b.digest(log.encode())


def run(a):
    z=engine(a.engine)
    common,two,events,who=load(z,a)
    p,v,count,n=(who[k] for k in ('p','v','count','n'))
    base=Record(z,a.out/'words',{},a.audit)
    t=Record(z,a.out/'paired',who,a.audit,'Agreement')
    if a.controls:
        controls(t,events,np.r_[common[0],two[0]],p,v,a.year,a.stop,count)
    def tested(mod,src,goals,data):
        r=t.check_module(mod,src,goals,[mod],True,lambda d:(d/'s0').write_bytes(data))
        t.need((t.root/mod/'s0').read_bytes()==data,'changed input '+mod)
        if not a.audit:print(mod,r['stats'],flush=True)
    name,source,targets=sign_source(a.year,a.stop,count,n)
    tested(name,source,targets,encode(events.tobytes()))
    signs=import_check(t,name,targets,[name],
          f'example : Reversals {name}.rows {a.year} {a.stop} {count} {n} := {name}.checked')
    parts=[]
    for i in range(0,len(common),a.group):
        chunk=np.hstack((common[i:i+a.group],two[i:i+a.group])).astype('<f8',copy=False)
        mod='StatesAt'+str(i)
        tested(mod,part(mod,i,len(chunk),p,v),[mod+'.valid'],encode(chunk.tobytes()))
        parts.append((mod,len(chunk)))
    final,src,goals=master(parts,p,v)
    ids=[m for m,k in parts]
    t.check_module(final,src,goals,ids,False,None)
    values=import_check(t,final,goals,ids,f'example : Valid {final}.rows 0 {len(common)} {p} {v} := {final}.valid')
    summary=dict(type='comparison of two numerical records, no error bound relative to an exact orbit',
        engine=z.pin.verify(),manifest=z.sha(t.root/'manifest.json'),decision_groups=1+len(parts),
        modules={m:z.sha(f) for m,f in t.arts.items()},targets=targets+goals,
        shared_events=n-SPLIT,fresh=[signs,values],**who)
    f=t.root/'summary.json'
    if f.exists() or a.audit:
        t.need(json.loads(f.read_bytes())==summary,'changed result')
    else:t.b.dump(f,summary)
    print(dict(years=[START,a.stop],common=len(common),events=n,annual=count,overlap=n-SPLIT,
               limits=[p,v],cpu=round(t.b.usage()-base.start,3),
               wall=round(time.monotonic()-base.wall,3),audit=a.audit),flush=True)


if __name__=='__main__':
    os.umask(0o077)
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('engine',type=Path)
    ap.add_argument('direct',type=Path)
    ap.add_argument('survey',type=Path)
    ap.add_argument('out',type=Path)
    ap.add_argument('--stop',type=int,default=END)
    ap.add_argument('--year',type=int,default=200000,help='latest externally verified event list')
    ap.add_argument('--group',type=int,default=2500)
    ap.add_argument('--audit',action='store_true')
    ap.add_argument('--controls',action='store_true')
    run(ap.parse_args())
