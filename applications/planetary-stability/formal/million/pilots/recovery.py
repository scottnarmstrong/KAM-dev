"""Check a three-iteration recovery guarantee at every selected survey frame.

The ordinary proposer supplies the initial approximations. The hypotheses
on its rounded outputs are checked by integer matrix products in Lean.
"""
from pathlib import Path
import argparse,sys,os,json,tempfile,subprocess
from pilots import engine,HERE,point,clock,combine,collect
from tabulate import Record

N=54
SIDE=1162*N
RULES=('Inverse','Newton','Sensitivity','Recovery')


def matrix(raw):
    """Match the 54 signed little-endian rows to the public packed form."""
    import base64
    tr=bytes.maketrans(b'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/',
                       bytes(range(48,112)))
    wire=bytearray()
    for i in range(N):
        row=bytearray(raw[16*N*i:16*N*(i+1)])
        for j in range(15,16*N,16):row[j]^=128
        wire.extend(bytes([48+3,48+40])+base64.b64encode(bytes(6)+row[::-1]).translate(tr))
    return bytes(wire)


def rust(z,f):
    data=f.read_bytes()
    tick=clock(f)
    z.grid.check_clock(f,tick)
    h=data[8:16]
    cmd=[z.grid.OUT/'propose','--framed']
    x=subprocess.run(cmd,input=b'SS9P'+data[8:]+bytes(1)+h,
        check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    payload=x.stdout[16:-20]
    z.need(x.stdout[:16]==b'SS9H'+h+len(payload).to_bytes(4,'little') and
           x.stdout[-20:]==bytes(4)+h+bytes(8),'wrong frame header or length')
    coordinates=point(f)
    first=payload[len(coordinates):]
    z.need(payload.startswith(coordinates) and len(first)==2*SIDE and
           first[:SIDE]==matrix(data[16+54*24:]),'wrong first frame')
    return first


def leaf(mod,n):
    lines=',\n  '.join(f'include_str "s{i}"' for i in range(n))
    return f'''module
public import Recovery
public meta import Recovery
public section
namespace {mod}
open SS9L.Recovery
@[expose] def rows : List String := [
  {lines}]
private theorem passed : all rows = true := by native_decide
theorem valid : Tested rows {n} := ⟨rfl,(tested passed).holds⟩
#print axioms valid
end {mod}
end
'''


def finish(labels,n):
    mod='SavedFrames'
    imports=''.join('public import '+m+'\n' for m in labels)
    text=combine([m+'.rows' for m in labels],'List.append')
    proof=combine([m+'.valid' for m in labels],'Tested.join')
    body=f'''module
{imports}
public section
namespace {mod}
open SS9 SS9.Join SS9L SS9L.Recovery SS9L.Refinement
@[expose] def rows : List String := {text}
theorem valid : Tested rows {n} := {proof}

theorem recovery (s : String) (hs : s ∈ rows) (F : Rows)
    (state : ℕ → ℤ) (err : ∀ x, ‖act F x - act (base s) x‖ ≤ 23/10^11 * ‖x‖) :
    (∀ i, refineThree F (seed s) i < 2^(128*54)) ∧
    Frames.frame ⟨state,F,refineThree F (seed s)⟩ = true :=
  valid.recover s hs F state err

theorem weighted (s : String) (hs : s ∈ rows) (F : Rows)
    (state : ℕ → ℤ) (b : Forward F)
    (err : ∀ x, ‖act (seed s) (act (base s) x - act F x)‖ ≤ 13/100 * ‖x‖) :
    (∀ i, refineThree F (seed s) i < 2^(128*54)) ∧
    Frames.frame ⟨state,F,refineThree F (seed s)⟩ = true :=
  Refinement.weighted (valid.holds s hs) b state err

#print axioms valid
#print axioms recovery
#print axioms weighted
end {mod}
end
'''
    return mod,body,[mod+'.'+v for v in ['valid','recovery','weighted']]


def controls(z,t,sample):
    from frames import encode,DEN
    import numpy as np
    I=np.eye(N,dtype=object)*DEN
    # Deliberately fail the size, inverse norm and residual inequalities.
    samples=[sample,encode([I,I]),encode([I*2,I//2]),encode([I,2*I]),encode([I,0*I]),
             encode([I//564000000,I*564000000]),sample[SIDE:]+sample[:SIDE]]
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        checks=[]
        for i,v in enumerate(samples):
            (d/f's{i}').write_bytes(v)
            checks.append(('' if i<2 else '! ')+f'all [include_str "s{i}"]')
        expr=' &&\n    '.join('('+a+')' for a in checks)
        src=f'''module
import Recovery
meta import Recovery
open SS9L.Recovery
example : ({expr}) = true := by native_decide
'''
        msg,stats=t.b.compile_module(t.lean,d,'RepairControls',src,{},True)
        z.need(not msg.strip(),'unexpected diagnostic '+msg[:260])
        print('controls',len(checks),stats,flush=True)

def run(a):
    z=engine(a.engine)
    g,other,coverage=collect(z,a)
    files=sorted(g+other,key=clock)
    z.need(len(files)==len(set(map(clock,files))) and 1<=a.group<=256,'invalid cases')
    who=dict(driver_sha=z.sha(Path(__file__)),rules_sha={
        r:z.sha(HERE/(r+'.lean')) for r in RULES},coverage=coverage,points=len(files),
        groupsize=a.group,proposer=z.sha(z.grid.OUT/'propose'))
    for rule in RULES:t=Record(z,a.out/rule,who,a.audit,rule)
    b=t.b
    if a.controls:controls(z,t,rust(z,files[0]))
    groups=[]
    for k in range(0,len(files),a.group):
        fs=files[k:k+a.group]
        mod='MatrixGroup'+str(k)
        n=len(fs)
        src=leaf(mod,n)
        arr=[rust(z,f) for f in fs]
        def make(d):
            for i,data in enumerate(arr):(d/f's{i}').write_bytes(data)
        r=t.check_module(mod,src,[mod+'.valid'],[mod],True,make)
        z.need(all((t.root/mod/f's{i}').read_bytes()==v for i,v in enumerate(arr)),
               'different frame or inverse')
        if not a.audit:print(k,n,r['stats'],flush=True)
        groups.append(mod)
    mod,src,targets=finish(groups,len(files))
    t.check_module(mod,src,targets,groups,False,None)
    check=f'''module
import SavedFrames
open SS9L.Recovery
example : Tested SavedFrames.rows {len(files)} := SavedFrames.valid
'''+''.join('#print axioms '+q+'\n' for q in targets)
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(t.lean,Path(work),'ImportRecovery',check,t.arts,False)
        b.check_log(log,targets,groups)
    result=dict(type='rounded inverse recovery near isolated survey frames',
                **who,engine=z.pin.verify(),targets=targets,decision_groups=len(groups),
                first=clock(files[0]),last=clock(files[-1]),grid=len(g),other=len(other),
                modules={m:z.sha(f) for m,f in t.arts.items()},audit=b.digest(log.encode()))
    f=a.out/'summary.json'
    if a.audit or f.exists():z.need(json.loads(f.read_bytes())==result,'different recovery check')
    else:b.dump(f,result)
    print(dict(points=len(files),targets=targets,imported=stats,audit=a.audit),flush=True)


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('points',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--group',type=int,default=128)
    p.add_argument('--controls',action='store_true')
    p.add_argument('--audit',action='store_true')
    p.set_defaults(annual=None,start=0)
    run(p.parse_args())
