"""Apply the inverse representability theorem to a verified list of frame pairs."""
from pathlib import Path
import argparse, json, os, sys, tempfile
from tabulate import Record, engine, HERE
from pilots import publish


def run(a):
    z=engine(a.engine)
    b,need,sha=z.b,z.need,z.sha
    directory=a.frames.resolve()
    data=json.loads((directory/'summary.json').read_bytes())
    proof=directory/'rules'
    need(data['engine']==z.pin.verify() and data['manifest']==sha(directory/'manifest.json')
         and (proof/'Sensitivity.lean').read_bytes()==(HERE/'Sensitivity.lean').read_bytes(),
         'changed frame test')
    need(json.loads((proof/'index.json').read_bytes())==
         {f.name:sha(f) for f in proof.iterdir() if f.name!='index.json'},'changed frame proof')
    arts={m:directory/m/(m+'.olean') for m in data['modules']}
    need(data['modules']=={m:sha(f) for m,f in arts.items()},'changed compiled frame theorem')
    labels=[m for m in arts if m!='SharedFrames']
    n=data['cases']
    need(len(labels)==data['decision_groups'] and
         all(m.startswith('PairBatch') for m in labels),'wrong labels')
    b.check_log((directory/'SharedFrames/SharedFrames.log').read_text(),data['targets'],labels)
    prior=b.lean_path
    b.lean_path=lambda:str(proof)+os.pathsep+prior()
    t=Record(z,a.out,dict(pairs=sha(directory/'summary.json'),method=sha(Path(__file__))),
             a.audit,'Inverse')
    generic=['SS9L.Inverses.'+name for name in ['approximate','available','nearby']]
    checks='module\nimport Inverse\n'+''.join('#print axioms '+q+'\n' for q in generic)
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(t.lean,Path(work),'GridPrecision',checks,{},False)
        b.check_log(log,generic,[])
    if not a.audit:(t.root/'standalone.log').write_text(log)
    need(log==(t.root/'standalone.log').read_text(),'generic assumptions')
    module='SuitableInverse'
    targets=[module+'.'+k for k in ['at_pair','at_sample']]
    definitions='''open SS9 SS9.Join SS9L.Sensitivity SS9L
'''
    goal='''(s : String) (hs : s ∈ SharedFrames.rows) (t : ℝ) (ht : |t| ≤ 1000)
    (F : Rows) (state : ℕ → ℤ)
    (perturb : ∀ x, ‖act F x - line (entry s) t x‖ ≤ 1/10^10 * ‖x‖) :
    ∃ P : Rows, (∀ i, P i < 2^(128*54)) ∧ Frames.frame ⟨state,F,P⟩ = true'''
    text=f'''module
public import SharedFrames
public import Inverse
import Mathlib.Tactic.NormNum

public section
namespace {module}
{definitions}
theorem at_pair {goal} :=
  Inverses.nearby _ _ _ (SharedFrames.estimates s hs t ht) perturb

theorem at_sample (s : String) (hs : s ∈ SharedFrames.rows) (state : ℕ → ℤ) :
    ∃ P : Rows, (∀ i, P i < 2^(128*54)) ∧
      Frames.frame ⟨state,(entry s).sample,P⟩ = true := by
  apply at_pair s hs 0 (by norm_num)
  intro x
  simp only [line,zero_smul,add_zero,sub_self,norm_zero]
  exact mul_nonneg (by norm_num) (norm_nonneg _)

#print axioms at_pair
#print axioms at_sample
end {module}
end
'''
    path=t.root/module
    if not path.exists() and not a.audit:
        with publish(path) as out:
            log,stats=b.compile_module(t.lean,out,module,text,arts,False)
            b.check_log(log,targets,labels)
            (out/'setup.json').unlink()
    need((path/(module+'.lean')).read_text()==text,'wrong Lean source')
    b.check_log((path/(module+'.log')).read_text(),targets,labels)
    arts[module]=path/(module+'.olean')
    code=f'''module
import {module}
{definitions}
example : ListTest SharedFrames.rows {n} := SharedFrames.valid
example {goal} := {module}.at_pair s hs t ht F state perturb
'''+''.join('#print axioms '+q+'\n' for q in targets)
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(t.lean,Path(work),'RecheckSuitable',code,arts,False)
        b.check_log(log,targets,labels)
    result=dict(type='existence of a passing inverse for frame inputs near the indicated matrix lines',
                radius='1/10^10',factor=1000,frames=n,
                engine=z.pin.verify(),manifest=sha(t.root/'manifest.json'),generic=generic,
                modules={m:sha(f) for m,f in arts.items()},audit=b.digest(log.encode()),targets=targets)
    f=t.root/'summary.json'
    if a.audit or f.exists():need(json.loads(f.read_bytes())==result,'different proof')
    else:b.dump(f,result)
    print(dict(pairs=n,targets=targets,audit=a.audit,decision_groups=len(labels)),flush=True)


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('frames',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--audit',action='store_true')
    run(p.parse_args())
