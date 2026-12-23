"""Directional perturbations at the common SS9 frame checkpoints.

At ticks on the 250-year grid compare the saved integer frame A with
the rounded numerical frame G. A short polynomial in t is proposed as an
approximate inverse to G + 1000 t (A-G). All coefficients are signed
dyadics, rounded to the common denominator 2^96.
"""
from pathlib import Path
import math, numpy as np, json, os, sys, hashlib
from fractions import Fraction as R

N=54
STEP=250
DEN=2**96
START=150000
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'million'))
import checkpoints as archive


def need(ok,message):
    if not ok:raise ValueError(message)


def sha(file):
    with file.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()


def integer_frame(f,y):
    raw=f.read_bytes()
    need(raw[:16]==b'SS901'+bytes(3)+(128*y).to_bytes(8,'little') and len(raw)==47968,
         'wrong integer date or size')
    words=[int.from_bytes(raw[i:i+16],'little',signed=True)
           for i in range(16+24*N,len(raw),16)]
    return np.array(words,dtype=object).reshape(N,N)


def survey_frame(f,y):
    n=1+N+N*N
    with f.open('rb') as s:
        s.seek((y-START)//STEP*n*8)
        row=s.read(n*8)
    data=np.frombuffer(row,dtype='<f8')
    need(len(data)==n and data[0]==128*y and np.isfinite(data).all(),'survey date or contents')
    return np.array([round(math.ldexp(x,96)) for x in data[N+1:]],dtype=object).reshape(N,N)


def matrices(y,table,inputs):
    need(y>=START and (y-START)%STEP==0,'wrong date')
    source=archive.saved(inputs,'later',y)
    return integer_frame(source,y),survey_frame(table,y)


def norm(M):
    return int(np.max(np.abs(M).sum(axis=1)))


def rounded(A):
    return (A+DEN**2//2)//DEN**2


def propose(A,G,scale=1000,check=True):
    D=scale*(A-G)
    I=np.eye(N,dtype=np.int64).astype(object)*(DEN**2)
    x=np.linalg.inv(G.astype(float)*2.**-96)
    p=np.asarray([[round(math.ldexp(v,96)) for v in row] for row in x],dtype=object)
    for it in range(3):
        p=p+rounded((I-p@G)@p)
    coeff=[p]
    for j in range(3):coeff.append(-rounded((coeff[-1]@D)@p))
    if not check:return coeff
    rows=[I-p@G]+[coeff[j]@D+coeff[j+1]@G for j in range(3)]+[coeff[-1]@D]
    result=dict(F=norm(A),G=norm(G),H=norm(D),
                inverse=[norm(a) for a in coeff],defect=[norm(c) for c in rows])
    return coeff,result


def describe(s):
    return dict(F=s['F']/DEN,G=s['G']/DEN,H=s['H']/DEN,
                P=[v/DEN for v in s['inverse']],R=[v/DEN**2 for v in s['defect']])

import base64

DIGITS=bytes.maketrans(b'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/',
                       bytes(range(48,112)))


def encode(items):
    body=[]
    for M in items:
        need(M.shape==(54,54),'unexpected matrix shape')
        for row in M:
            word=b''.join((int(x)+2**127).to_bytes(16,'little') for x in row)
            wire=base64.b64encode(bytes(6)+word[::-1]).translate(DIGITS)
            need(len(wire)==1160,'row size')
            body.append(bytes([48+3,48+40])+wire)
    return b''.join(body)

import argparse, tempfile, time
from tabulate import Record, engine
from pilots import combine,HERE


def leaf(name,n):
    x=','.join(f'include_str "s{i}"' for i in range(n))
    w=','.join(f'include_str "p{i}"' for i in range(n))
    return f'''module
public import Sensitivity
public meta import Sensitivity
public section
namespace {name}
open SS9L.Sensitivity
@[expose] def rows : List String := [{x}]
private def aux : List String := [{w}]
private theorem passed : all rows aux = true := by native_decide
theorem valid : ListTest rows {n} := ⟨rfl,correct passed⟩
#print axioms valid
end {name}
end
'''


def finish(labels,n):
    imp='\n'.join('public import '+m for m in labels)
    data=combine([m+'.rows' for m in labels],'List.append')
    proof=combine([m+'.valid' for m in labels],'ListTest.join')
    return f'''module
{imp}
public section
namespace SharedFrames
open SS9 SS9L.Sensitivity
@[expose] def rows : List String := {data}

theorem valid : ListTest rows {n} := {proof}

theorem each (i : ℕ) (hi : i < {n}) :
    Stable (entry (rows[i]'(by rw [valid.length]; exact hi))) :=
  valid.tested _ (List.getElem_mem _)

theorem estimates (s : String) (hs : s ∈ rows) (t : ℝ) (ht : |t| ≤ 1000) (x : State 3) :
    ‖line (entry s) t x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 600000000 * ‖line (entry s) t x‖ :=
  valid.tested s hs t ht x

#print axioms valid
#print axioms each
#print axioms estimates
end SharedFrames
end
'''


def origin(a):
    end=a.through
    need(START<=end<=archive.LAST and end%STEP==0,'unknown external checkpoint')
    start=json.loads((a.survey/'start.json').read_bytes())
    need(start['start']==START and start['through']>=end and start['frequency']==128 and
         start['inverse_stride']==1 and start['inputs'][start['checkpoint']]==archive.checkpoint('later',START),
         'unexpected survey')
    n=(end-START)//STEP+1
    table=a.survey/'frames.f64'
    size=n*(1+N+N*N)*8
    with table.open('rb') as raw:
        prefix=raw.read(size)
        need(len(prefix)==size,'too few numerical frames')
    integer={}
    for y in range(START,end+1,STEP):
        f=archive.saved(a.inputs,'later',y)
        expected=archive.checkpoint('later',y)
        need(expected==sha(f),'different integer checkpoint')
        integer[f.name]=expected
    return dict(generator=sha(Path(__file__)),rows=n,start=START,through=end,group=a.group,
                calendar=STEP,survey_start=sha(a.survey/'start.json'),survey_prefix_bytes=size,
                survey_prefix=hashlib.sha256(prefix).hexdigest(),
                integer_report=sha(archive.REPORTS/'overlap.json'),integer=integer)


def controls(t,A,G):
    z=t.z
    p=propose(A,G,check=False)
    bad=np.zeros_like(A)
    v=G.copy()
    v[0,0]+=DEN//100
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        for i,pair in enumerate([(A,G),(A,v),(bad,bad)]):
            (d/f's{i}').write_bytes(encode(pair))
        for i,coeff in enumerate([p,[bad]*4,[p[0],bad,p[2],p[3]]]):
            (d/f'p{i}').write_bytes(encode(coeff))
        code='''module
import Sensitivity
meta import Sensitivity
open SS9L.Sensitivity
private def valid (s p : String) := test (entry s) (witness p)
example : (valid (include_str "s0") (include_str "p0") &&
  !valid (include_str "s1") (include_str "p0") &&
  !valid (include_str "s2") (include_str "p1") &&
  !valid (include_str "s0") (include_str "p2") &&
  !all [include_str "s0"] []) = true := by native_decide
'''
        log,stats=t.b.compile_module(t.lean,d,'CheckDirectionControls',code,{},True)
        need(not log.strip(),'control diagnostics')
        print('five controls',stats,flush=True)


def run(a):
    need(1<=a.group<=64,'bad batch size')
    who=origin(a)
    z=engine(a.engine)
    t=Record(z,a.out,who,a.audit,'Sensitivity')
    b=t.b
    table=a.survey/'frames.f64'
    if a.controls:controls(t,*matrices(a.through,table,a.inputs))
    labels,records=[],[]
    n=who['rows']
    for k in range(0,n,a.group):
        name='PairBatch'+str(k)
        label=t.root/(name+'.json')
        stored=label.exists()
        if stored:known=json.loads(label.read_bytes())
        length=min(a.group,n-k)
        need(stored or not a.audit,'missing frame record')
        pairs,coeff,meta=[],[],[]
        for i in range(length):
            year=START+(k+i)*STEP
            A,G=matrices(year,table,a.inputs)
            pairs.append(encode([A,G]))
            if not stored or a.replay:
                p,stats=propose(A,G)
                coeff.append(encode(p))
                meta.append(dict(year=year,upper_estimates=stats,
                                 proposal=b.digest(coeff[-1]),input=b.digest(pairs[-1])))
            else:meta.append(known[i])
            need(meta[-1]['year']==year and meta[-1]['input']==b.digest(pairs[-1]),'frame identity')
        def write(d):
            for i,(s,p) in enumerate(zip(pairs,coeff,strict=True)):
                (d/f's{i}').write_bytes(s)
                (d/f'p{i}').write_bytes(p)
        rec=t.check_module(name,leaf(name,length),[name+'.valid'],[name],True,write)
        for i,s in enumerate(pairs):
            need((t.root/name/f's{i}').read_bytes()==s,'wrong public pair')
        if stored:need(known==meta,'different cubic proposal')
        else:b.dump(label,meta)
        if not a.audit:print(k,length,rec['stats'],flush=True)
        labels.append(name)
        records.extend(meta)
    master='SharedFrames'
    targets=[master+'.'+q for q in ['valid','each','estimates']]
    t.check_module(master,finish(labels,n),targets,labels,False,None)
    check=f'''module
import SharedFrames
open SS9 SS9L.Sensitivity
example : ListTest SharedFrames.rows {n} := SharedFrames.valid
example (s : String) (hs : s ∈ SharedFrames.rows) (t : ℝ) (ht : |t| ≤ 1000) (x : State 3) :
    ‖line (entry s) t x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 600000000 * ‖line (entry s) t x‖ :=
  SharedFrames.estimates s hs t ht x
'''+''.join('#print axioms '+q+'\n' for q in targets)
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(t.lean,Path(work),'DirectionAudit',check,t.arts,False)
        b.check_log(log,targets,labels)
    need(origin(a)==who,'source changed')
    result=dict(type='matrix norms on measured lines only, no flow claim',cases=n,
                manifest=z.sha(t.root/'manifest.json'),engine=z.pin.verify(),targets=targets,
                decision_groups=len(labels),modules={m:z.sha(f) for m,f in t.arts.items()},
                audit=b.digest(log.encode()),evidence=b.digest(json.dumps(records,sort_keys=True).encode()))
    path=t.root/'summary.json'
    if path.exists() or a.audit:
        need(json.loads(path.read_bytes())==result,'changed result')
    else:b.dump(path,result)
    print(dict(years=[START,a.through],frames=n,cpu=round(b.usage()-t.start,3),
               wall=round(time.monotonic()-t.wall,3),audit=a.audit),flush=True)


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('survey',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--group',type=int,default=32)
    p.add_argument('--through',type=int,default=200000)
    p.add_argument('--inputs',type=Path,required=True)
    p.add_argument('--audit',action='store_true')
    p.add_argument('--controls',action='store_true')
    p.add_argument('--replay',action='store_true')
    run(p.parse_args())
