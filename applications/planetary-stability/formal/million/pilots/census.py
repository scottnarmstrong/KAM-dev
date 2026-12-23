"""Verify the annual radial test of the ten-body numerical orbit.

All input rows contain 13 binary64 words, the time and twelve heliocentric
coordinates. A positive conclusion concerns any solution satisfying the
checked annual tolerances and the continuous energy and distance bounds.
"""
from pathlib import Path
import argparse, sys, os, json, time, tempfile, importlib.util
from pilots import engine, PROJECT, HERE
from tabulate import Record, encode

RULES=('Tabulated','TwoForces','TwoChanges','YearBend','YearClass','YearData','YearTable')
SPECIAL=575130


def block(mod,k,n,changes):
    return f'''module
public import YearTable
public meta import YearTable
public section
namespace {mod}
open SS9L.Census

@[expose] def rows := read {n} (include_str "s0").toUTF8
  (include_str "s1").toUTF8 (include_str "s2").toUTF8
private theorem passed : cached rows {k} {n} {changes} = true := by native_decide
theorem valid : Verified rows {k} {n} {changes} := cached_correct passed
#print axioms valid

end {mod}
end
'''


PIECES = """
private def boundary (x : ByteArray) : ℕ → ℕ :=
  fun i ↦ SS9L.Recorded.take x (11*i) 11 0

private structure Piece (a : Table) (k m s : ℕ) (u v : ByteArray) : Prop where
  proof : Verified a k m s
  left : a 0 = boundary u
  right : a m = boundary v

variable {a b : Table} {k m n s t : ℕ} {u v w d : ByteArray}

private theorem piece (h : Verified (SS9L.Census.read m u d v) k m s) :
    Piece (SS9L.Census.read m u d v) k m s u v := by
  refine ⟨h, rfl, ?_⟩
  funext j
  unfold SS9L.Census.read boundary
  rw [ite_eq_right (Nat.ne_of_gt h.positive), ite_eq_left (Eq.refl m)]

private theorem combine (x : Piece a k m s u v) (y : Piece b (k+m) n t v w) :
    Piece (stack a b m) k (m+n) (s+t) u w := by
  have mid := x.right.trans y.left.symm
  exact ⟨x.proof.join y.proof mid, (left_at mid (Nat.zero_le _)).trans x.left,
    (right_at a b m n).trans y.right⟩
"""


def aggregate(parts):
    if len(parts)==1:
        m,n=parts[0]
        return m+'.rows','(piece '+m+'.valid)',n
    i=len(parts)//2
    a,p,k=aggregate(parts[:i])
    b,q,l=aggregate(parts[i:])
    return f'(stack {a} {b} {k})',f'(combine {p} {q})',k+l


def master(parts,count):
    name='RadialTable'
    value,proof,n=aggregate(parts)
    imports=''.join('public import '+m+'\n' for m,k in parts)
    targets=['verified','annual_count','consequence']
    src=f'''module
{imports}
public section
noncomputable section
namespace {name}
open SS9 SS9.Bands SS9.ExtendedAxis Set
open SS9L SS9L.Two SS9L.Census
open SS9L.Recorded (Table stack)
{PIECES}

@[expose] def rows : Table := {value}

theorem verified : Verified rows 0 {n} {count} :=
  {proof}.proof

theorem annual_count : counted rows 0 {n} = {count} := verified.number

theorem consequence {{u : ℝ → State 3}} (ode : Follows acceleration u 0 {n})
    (safe : ∀ t ∈ Icc (0:ℝ) {n}, InBands (u t).1)
    (axes : ∀ t ∈ Icc (0:ℝ) {n}, Within (u t))
    (near : ∀ i : ℕ, i ≤ {n} → Matches (observation (rows i)) (radial u i) (radialSpeed u i)) :
    Count (radial u) (radialSpeed u) 0 {n} {count} := by
  exact verified.physical ode safe axes near

'''+''.join('#print axioms '+q+'\n' for q in targets)+f'''end {name}
end
end
'''
    return name,src,[name+'.'+q for q in targets]


def raw(records):
    a=encode(records.tobytes())
    row=11*13
    return (a[:row],a[row:-row],a[-row:])


def supply(d,lines):
    for i,chunk in enumerate(lines):(d/f's{i}').write_bytes(chunk)

def name(k,n):
    return f'RadiiFrom{k}To{k+n}'


def controls(z,t,rows,labels):
    def trial(d,k,n,s):
        parts=raw(rows[k:k+n+1])
        files=[]
        for part in parts:
            f=f's{len(files)+d}'
            (location/f).write_bytes(part)
            files.append(f'(include_str "{f}").toUTF8')
        return f'cached (read {n} {" ".join(files)}) {k} {n} {s}'
    with tempfile.TemporaryDirectory() as test:
        location=Path(test)
        x=trial(0,0,1,int(labels[0]))
        y=trial(3,0,1,int(labels[0])+1)
        expr='('+x+') && ! ('+y+') && ! ('+x.replace(') 0 1 ',') 1 1 ')+')'
        if len(rows)>SPECIAL+1:
            a=trial(6,SPECIAL,1,2)
            b=trial(9,SPECIAL,1,0)
            expr+=f' && ({a}) && ! ({b})'
        src=f'''module
import YearTable
meta import YearTable
open SS9L.Census
example : ({expr}) = true := by native_decide
'''
        msg,stats=t.b.compile_module(t.lean,location,'CheckNear',src,{},True)
        z.need(not msg.strip(),'unexpected diagnostic '+msg[:260])
        print('controls',len(expr.split(' && ')),stats,flush=True)


def run(a):
    import numpy as np,re
    folder=PROJECT/'million/collocation'
    sys.path.insert(0,str(folder))
    spec=importlib.util.spec_from_file_location('direct_review',folder/'review.py')
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    src,table,_,_,events=module.load(a.run)
    z=engine(a.engine)
    years=src['years']
    z.need(0<years==len(table)-1 and 2<=a.group<=50000,'coverage')
    rows=table[:,[0,*range(22,28),*range(49,55)]]
    dates=(events[:,0].astype(int)-1)//256
    labels=np.bincount(dates,minlength=years)
    z.need(list(np.flatnonzero(labels>1))==([SPECIAL] if years>SPECIAL else []) and
           max(labels)<=2 and int(labels.sum())==len(events),'event counts')
    who=dict(driver_sha=z.sha(Path(__file__)),rules_sha={k:z.sha(HERE/(k+'.lean')) for k in RULES},
             annual=z.sha(a.run/'annual.f64'),run=z.sha(a.run/'result.json'),years=years,group=a.group)
    packs=[]
    for rule in RULES:
        d=a.out/('proofs' if rule==RULES[-1] else rule)
        t=Record(z,d,who,a.audit,rule)
        packs.append(z.sha(t.root/'manifest.json'))
    def label(mod):
        z.need(re.fullmatch('RadiiFrom[0-9]+To[0-9]+',mod),'bad name')
        return f'_private.{mod}.0.{mod}.{z.b.SUFFIX}'
    z.b.decide_name=label
    if a.controls:controls(z,t,rows,labels)
    parts=[]
    for k in range(0,years,a.group):
        n=min(years-k,a.group)
        mod=name(k,n)
        count=int(labels[k:k+n].sum())
        data=raw(rows[k:k+n+1])
        code=block(mod,k,n,count)
        rec=t.check_module(mod,code,[mod+'.valid'],[mod],True,lambda d:supply(d,data))
        z.need(all((t.root/mod/f's{i}').read_bytes()==line for i,line in enumerate(data)),
               'different input bytes '+mod)
        parts.append((mod,n))
        if not a.audit:print(k,n,count,rec['stats'],flush=True)
    z.need(sum(n for m,n in parts)==years,'missing years')
    mod,code,targets=master(parts,len(events))
    names=[m for m,n in parts]
    summary=t.check_module(mod,code,targets,names,False,None)
    check=f'''module
import RadialTable
open SS9 SS9.Bands SS9.ExtendedAxis SS9L SS9L.Two SS9L.Census Set
example : Verified RadialTable.rows 0 {years} {len(events)} := RadialTable.verified
example {{u : ℝ → State 3}} (h : Follows acceleration u 0 {years})
    (s : ∀ t ∈ Icc (0:ℝ) {years}, InBands (u t).1)
    (t : ∀ i ∈ Icc (0:ℝ) {years}, Within (u i))
    (near : ∀ i : ℕ, i ≤ {years} →
      Matches (observation (RadialTable.rows i)) (radial u i) (radialSpeed u i)) :
    Count (radial u) (radialSpeed u) 0 {years} {len(events)} := RadialTable.consequence h s t near
'''+''.join('#print axioms '+q+'\n' for q in targets)
    with tempfile.TemporaryDirectory() as d:
        log,stats=z.b.compile_module(t.lean,Path(d),'ReadCensus',check,t.arts,False)
        z.b.check_log(log,targets,names)
    doc=dict(type='annual tolerance criterion, physical result has hypotheses',**who,
             manifests=packs,engine=z.pin.verify(),targets=targets,decisions=len(parts),
             rows=len(rows),crossings=len(events),ordinary=int((labels==1).sum()),
             double_year=list(map(int,np.flatnonzero(labels==2))),
             modules={k:z.sha(f) for k,f in t.arts.items()},audit=z.b.digest(log.encode()))
    dest=a.out/'summary.json'
    if a.audit or dest.exists():z.need(doc==json.loads(dest.read_bytes()),'changed result')
    else:z.b.dump(dest,doc)
    print(dict(years=years,crossings=len(events),double=doc['double_year'],native=len(parts),
               join=summary['stats'],imported=stats,audit=a.audit),flush=True)


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('run',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--group',type=int,default=25000)
    p.add_argument('--controls',action='store_true')
    p.add_argument('--audit',action='store_true')
    run(p.parse_args())
