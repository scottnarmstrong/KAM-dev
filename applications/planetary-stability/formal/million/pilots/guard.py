"""Check production energy tolerance and all recorded numerical margins in Lean.

The input contains the actual 25-year binary64 extrema, for which the
conclusion is unconditional. Applying the test to a prospective node requires
a separate premise that its radii and speeds are close to values in the row.
"""
from pathlib import Path
import argparse,sys,os,json,tempfile,time
import tabulate as tab
from pilots import engine, PROJECT, HERE


def leaf(mod,k,n,c):
    return f'''module
public import GuardBands
public meta import GuardBands
public section
namespace {mod}
open SS9L.Buffered
@[expose] def input : ByteArray := (include_str "s0").toUTF8
@[expose] def rows := SS9L.Recorded.read input
private theorem passed : check input {k} {n} {c} = true := by native_decide
theorem valid : Assessment rows {k} {n} {c} := correct passed
#print axioms valid
end {mod}
end
'''


def master(groups):
    mod='NumericalRecord'
    inputs,proof,n,c=tab.combine(groups)
    proof=proof.replace('Summary.join','Assessment.join')
    imports='\n'.join('public import '+m for m,k,w,s in groups)
    goals=['valid','total','distance','axis','accept','moved']
    audit='\n'.join('#print axioms '+t for t in goals)
    return mod,f'''module
{imports}
public section
namespace {mod}
open SS9 SS9.Bands SS9L SS9L.Buffered
open SS9L.Recorded (Table stack changes lower upper)
@[expose] def rows : Table := {inputs}

theorem valid : Assessment rows 0 {n} {c} :=
  {proof}

theorem total : changes rows {n} = {c} := valid.total

theorem distance (i k : Nat) (hi : i < {n}) (hk : k < 45)
    (r : ℝ) (hr : 0 ≤ r) (s : inside (rows i) k (r^2)) :
    (low k:ℝ)/10^6 + 1/200 < r ∧ r < (high k:ℝ)/10^6 - 1/200 :=
  valid.gap i k hi hk r hr s

theorem axis (i k : Nat) (hi : i < {n}) (hk : k < 9) :
    985/1000 ≤ lower (rows i) (45+k) ∧ upper (rows i) (45+k) ≤ 1015/1000 :=
  valid.axis i k hi hk

theorem accept (i : Nat) (hi : i < {n}) (v : Wide.Node) (hv : fits (rows i) v) :
    AxisRead.test v = true := valid.accept i hi v hv

theorem moved (i k : Nat) (hi : i < {n}) (hk : k < 45) (r x : ℝ)
    (hr : 0 ≤ r) (s : inside (rows i) k (r^2)) (move : |x - r| ≤ 1/200) :
    (low k:ℝ)/10^6 < x ∧ x < (high k:ℝ)/10^6 :=
  valid.moved i k hi hk r x hr s move

{audit}
end {mod}
end
''',[mod+'.'+g for g in goals]


def controls(z,t,sample):
    from struct import pack,unpack
    values=unpack('<298d',sample)
    count=int(values[1])
    rows=[sample]
    for j,x in [(2,.271**2),(76,.508**2),(2+44,13.004**2),(76+44,85.996**2),
                (2+45,.98499),(76+45,1.01501),(2+53,.98499),(76+53,1.01501)]:
        rows.append(sample[:8*j]+pack('<d',x)+sample[8*j+8:])
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        checks=[]
        for i,s in enumerate(rows):
            (d/f's{i}').write_bytes(tab.encode(s))
            tail=f'(include_str "s{i}").toUTF8 0 1 {count}'
            checks.extend(['Recorded.check '+tail,('! ' if i else '')+'Buffered.check '+tail])
        expr=' &&\n    '.join('('+x+')' for x in checks)
        code=f'''module
import GuardBands
meta import GuardBands
open SS9L
example : ({expr}) = true := by native_decide
'''
        log,stats=t.b.compile_module(t.lean,d,'GuardControls',code,{},True)
        z.need(not log.strip(),'unexpected diagnostic '+log[:180])
        print('additional controls',len(checks),stats,flush=True)


def run(a):
    import importlib.util
    directory=PROJECT/'million/collocation'
    sys.path.insert(0,str(directory))
    spec=importlib.util.spec_from_file_location('direct_review',directory/'review.py')
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    src,_,_,table,events=module.load(a.run)
    z=engine(a.engine)
    z.need(0<a.group<=2000,'bad group size')
    who=dict(rows=len(table),years=src['years'],raw=z.sha(a.run/'extrema.f64'),
             run=z.sha(a.run/'result.json'),group=a.group,driver_sha=z.sha(Path(__file__)),
             imports=[z.sha(HERE/(key+'.lean')) for key in ['Tabulated','EnergyMargin']])
    base=tab.Record(z,a.out/'words',{},a.audit)
    tab.Record(z,a.out/'energy',{},a.audit,'EnergyMargin')
    t=tab.Record(z,a.out/'table',who,a.audit,'GuardBands')
    b=t.b
    if a.controls:
        tab.controls(z,t,table[0].tobytes())
        controls(z,t,table[0].tobytes())
    labels,groups=[],[]
    for k in range(0,len(table),a.group):
        chunk=table[k:k+a.group]
        data=tab.encode(chunk.tobytes())
        mod='RowsAt'+str(k)
        n=len(chunk)
        c=sum(map(int,chunk[:,1]))
        text=leaf(mod,k,n,c)
        record=t.check_module(mod,text,[mod+'.valid'],[mod],True,
                              lambda d:(d/'s0').write_bytes(data))
        z.need((t.root/mod/'s0').read_bytes()==data,'reported binary64 words differ')
        labels.append(mod)
        groups.append((mod,k,n,c))
        if not a.audit:print(k,n,c,record['stats'],flush=True)
    name,source,targets=master(groups)
    n=sum(row[2] for row in groups)
    c=sum(row[3] for row in groups)
    z.need(n*25==src['years'] and c==len(events),'lost data')
    t.check_module(name,source,targets,labels,False,None)
    check=f'''module
import {name}
open SS9 SS9L SS9L.Buffered
example : Assessment {name}.rows 0 {n} {c} := {name}.valid
example : Recorded.changes {name}.rows {n} = {c} := {name}.total
example (i : Nat) (hi : i < {n}) (v : Wide.Node) (hv : fits ({name}.rows i) v) :
    AxisRead.test v = true := {name}.accept i hi v hv
'''+''.join('#print axioms '+q+'\n' for q in targets)
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(t.lean,Path(work),'RecordAudit',check,t.arts,False)
        b.check_log(log,targets,labels)
    result=dict(type='direct binary64 table and acceptance of energy test for nearby nodes',
                manifest=z.sha(t.root/'manifest.json'),engine=z.pin.verify(),
                sign_changes=c,targets=targets,decision_groups=len(labels),
                modules={m:z.sha(f) for m,f in t.arts.items()},audit=b.digest(log.encode()),**who)
    f=a.out/'summary.json'
    if f.exists() or a.audit:
        z.need(json.loads(f.read_bytes())==result,'changed result')
    else:b.dump(f,result)
    print(dict(years=src['years'],records=n,changes=c,cpu=round(b.usage()-base.start,3),
               wall=round(time.monotonic()-base.wall,3),
               audit=a.audit),flush=True)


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
