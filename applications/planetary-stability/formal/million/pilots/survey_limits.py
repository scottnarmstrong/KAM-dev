"""Check the exact entries of both survey tables in Lean.

This is a test of the reported numbers. Only a separate, connected
integration can validate an interval of the original orbit.
"""
from pathlib import Path
import argparse, sys, os, time, json, tempfile
from tabulate import Record, engine, encode, combine
from fractions import Fraction
import math
from pilots import PROJECT, HERE


def leaf(mod,k,n,c,cap,peak,missed):
    return f'''module
public import SurveyLimits
public meta import SurveyLimits
public section
namespace {mod}
open SS9L.MeasuredSurvey
open SS9L.Survey (read lower upper)
@[expose] def input : ByteArray := (include_str "s0").toUTF8
@[expose] def rows := read input
private theorem passed : check input {k} {n} {c} {cap} {peak} {missed} = true := by native_decide
theorem valid : Summary rows {k} {n} {c} {cap} {peak} {missed} := correct passed
#print axioms valid
end {mod}
end
'''


def master(groups,cap,peak,missed):
    mod='SurveyResults'
    inputs,proof,n,c=combine(groups)
    imports='\n'.join('public import '+m for m,k,w,s in groups)
    goals=['valid','total','distance','axis','frame','maximum','stress']
    audit='\n'.join('#print axioms '+t for t in goals)
    return mod,f'''module
{imports}
public section
namespace {mod}
open SS9L.MeasuredSurvey
open SS9L.Survey (read lower upper)
open SS9.Bands SS9L
open SS9L.Recorded (Table stack value changes)

@[expose] def rows : Table := {inputs}

theorem valid : Summary rows 0 {n} {c} {cap} {peak} {missed} :=
  {proof}

theorem total : changes rows {n} = {c} := valid.total

theorem distance (i k : Nat) (hi : i < {n}) (hk : k < 45) :
    (low k:Rat)+5000 < lower (rows i) k * 10^6 ∧
    upper (rows i) k * 10^6+5000 < (high k:Rat) :=
  valid.distance i k hi hk

theorem axis (i k : Nat) (hi : i < {n}) (hk : k < 9) :
    98 * (AxisRead.reference k:Rat) ≤ lower (rows i) (45+k) * 100000 ∧
    upper (rows i) (45+k) * 100000 ≤ 102 * (AxisRead.reference k:Rat) :=
  valid.axis i k hi hk

theorem frame (i : Nat) (hi : i < {n}) :
    2 * value (rows i 259) ≤ 22/10 ∧ value (rows i 260) ≤ {cap} ∧ {cap} ≤ 649995000 :=
  ⟨(valid.frame i hi).2.1,(valid.frame i hi).2.2.2⟩

theorem maximum : ({cap}:Rat) - 1 < value (rows {peak} 260) :=
  valid.maximum (by decide)

theorem stress : misses rows {n} = {missed} := valid.tests

{audit}
end {mod}
end
''',[mod+'.'+g for g in goals]


def controls(z,t,sample):
    from struct import pack,unpack
    values=unpack('<273d',sample)
    count=int(values[1])
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp)
        rows=[sample]
        for j,x in [(0,19203199.),(1,.5),(1,count+1.),(2,-.274),(130,.506),
                    (2+45,-.37),(130+45,.4),(2+54,1.e-305),(130+54,.5),
                    (2+63,float('-inf')),(130+63,float('nan')),
                    (66,19199999.),(194,19203201.),(258,19203201.),
                    (259,1.10001),(260,649995001.),(261,-.269),(262,-.139),
                    (263,52.),(264,1.),(265,-13.),(266,19199999.),(272,19203201.)]:
            rows.append(sample[:8*j]+pack('<d',x)+sample[8*j+8:])
        # Cases on opposite sides of both the stress and production cutoffs.
        boundaries = (541662500.,541662501.,649995000.,649995001.)
        for k,x in enumerate(boundaries):
            (d/f'b{k}').write_bytes(encode(sample[:2080]+pack('<d',x)+sample[2088:]))
        wires=list(map(encode,rows))
        wires+=[wires[0][:-1],wires[0][:-1]+b'!',b'o'+wires[0][1:]]
        for k,r in enumerate(wires):(d/f's{k}').write_bytes(r)
        cap=math.ceil(values[260])
        s='check (include_str "s0").toUTF8'
        checks=[f'! {s} 1 1 {count} {cap} 0 0',
                f'! {s} 0 1 {count+1} {cap} 0 0',
                f'! {s} 0 1 {count} {cap+1} 0 0',
                f'! {s} 0 1 {count} {cap-1} 0 0',
                f'! {s} 0 1 {count} {cap} 0 1']
        for k,x in enumerate(boundaries):
            s=f'check (include_str "b{k}").toUTF8 0 1 {count} {int(x)} 0'
            checks += [('! ' if k==3 else '')+s+' '+str(int(k>0)),
                       '! '+s+' '+str(int(k==0))]
            if k:
                checks.append(f'! SS9L.Survey.check (include_str "b{k}").toUTF8 0 1 {count}')
        for k in range(len(wires)):
            checks.append(('! ' if k else '')+f'check (include_str "s{k}").toUTF8 0 1 {count} {cap} 0 0')
        expr=' &&\n    '.join('('+x+')' for x in checks)
        src=f'''module
import SurveyLimits
meta import SurveyLimits
open SS9L.MeasuredSurvey
open SS9L.Survey (read lower upper)
example : ({expr}) = true := by native_decide
'''
        log,stats=t.b.compile_module(t.lean,d,'SurveyLimitsTests',src,{},True)
        z.need(not log.strip(),'test diagnostics '+log[:180])
        print('controls',len(checks),stats,flush=True)


def run(a):
    sys.path.insert(0,str(PROJECT/'million'))
    from geometry import audit
    import numpy as np
    (meta,_,_,blocks,_),(ranges,_,events,_,_)=audit(a.run)
    z=engine(a.engine)
    z.need(0<a.group<=2000,'bad group size')
    z.need(meta['start']==150000 and meta['frequency']==128 and meta['inverse_stride']==1,
           'expected 128 ticks per year with a complete survey of the frame')
    table=np.hstack((ranges,blocks)).astype('<f8',copy=False)
    z.need(table.shape[1]==273,'row width')
    peak=int(np.argmax(table[:,260]))
    cap=math.ceil(table[peak,260])
    failed=[int(6*Fraction(float(x))>5*649995000) for x in table[:,260]]
    missed=sum(failed)
    who=dict(ceil_inverse=cap,peak_row=peak,missed=missed,
             bounds=z.sha(HERE/'SurveyRecord.lean'),rows=len(table),start=meta['start'],through=meta['through'],
             raw=[z.sha(a.run/f) for f in ('ranges.f64','blocks.f64')],
             generator=z.sha(Path(__file__)),common=z.sha(HERE/'Tabulated.lean'),
             run=z.sha(a.run/'result.json'),group=a.group)
    base=Record(z,a.out/'words',{},a.audit)
    Record(z,a.out/'common',{},a.audit,'SurveyRecord')
    t=Record(z,a.out/'table',who,a.audit,'SurveyLimits')
    b=t.b
    if a.controls:controls(z,t,table[0].tobytes())
    labels,groups=[],[]
    for k in range(0,len(table),a.group):
        chunk=table[k:k+a.group]
        data=encode(chunk.tobytes())
        mod='SurveyAt'+str(k)
        n=len(chunk)
        c=sum(map(int,chunk[:,1]))
        text=leaf(mod,k,n,c,cap,peak,sum(failed[k:k+n]))
        record=t.check_module(mod,text,[mod+'.valid'],[mod],True,
                              lambda d:(d/'s0').write_bytes(data))
        z.need((t.root/mod/'s0').read_bytes()==data,'reported binary64 words differ')
        labels.append(mod)
        groups.append((mod,k,n,c))
        if not a.audit:print(k,n,c,record['stats'],flush=True)
    name,source,targets=master(groups,cap,peak,missed)
    n=sum(row[2] for row in groups)
    c=sum(row[3] for row in groups)
    z.need(n*25==meta['through']-meta['start'] and c==len(events),'lost data')
    t.check_module(name,source,targets,labels,False,None)
    check=f'''module
import {name}
open SS9L.MeasuredSurvey
open SS9L.Survey (read lower upper)
example : Summary {name}.rows 0 {n} {c} {cap} {peak} {missed} := {name}.valid
example : SS9L.Recorded.changes {name}.rows {n} = {c} := {name}.total
'''+''.join('#print axioms '+q+'\n' for q in targets)
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(t.lean,Path(work),'SurveyAudit',check,t.arts,False)
        b.check_log(log,targets,labels)
    result=dict(type='recorded binary64 extrema, without a bound on the error in the trajectory',
                manifest=z.sha(t.root/'manifest.json'),engine=z.pin.verify(),
                sign_changes=c,targets=targets,decision_groups=len(labels),
                modules={m:z.sha(f) for m,f in t.arts.items()},audit=b.digest(log.encode()),**who)
    f=t.root/'summary.json'
    if f.exists() or a.audit:
        z.need(json.loads(f.read_bytes())==result,'changed result')
    else:b.dump(f,result)
    print(dict(through=meta['through'],records=n,changes=c,missed=missed,
               ceil_inverse=cap,peak_row=peak,cpu=round(b.usage()-base.start,3),
               wall=round(time.monotonic()-base.wall,3),audit=a.audit),flush=True)


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('run',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--group',type=int,default=1000)
    p.add_argument('--audit',action='store_true')
    p.add_argument('--controls',action='store_true')
    run(p.parse_args())
