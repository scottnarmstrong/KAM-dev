"""Import verified parts before and after the frame change and join locally."""
import argparse, sys, json, shutil, tempfile
from pathlib import Path


def run(a):
    sys.path.insert(0,str(a.engine.resolve()/'formal/million'))
    import grid as g
    b=g.b
    g.need(g.root==a.engine.resolve(),'wrong engine')
    workers=[g.worker(f,None,True) for f in (a.before,a.after)]
    checks=[g.audit(w) for w in workers]
    left,right=workers
    lo,hi=left.grid.lo,right.grid.hi
    g.need(0<lo and left.grid.hi==right.grid.lo==g.SEAM and
           lo%128==hi%128==0 and left.center==right.center,'unmatched dates or state')
    art={}
    leaves=[]
    for w in workers:
        m=w.grid
        label=g.module(m.lo,m.hi)
        art[label]=w.path((m.lo,m.hi))/(label+'.olean')
        leaves.extend(m.leaves(m.lo,m.hi))
    before,after=list(art)
    name='LocalTransfer'
    T=(hi-lo)//128
    targets=[name+'.nearby',name+'.at_origin']
    file=Path(__file__).with_name('LocalChange.lean')
    root=a.out.resolve()
    first=left.path((lo,g.SEAM))/'left.txt'
    plan=dict(start=lo,end=hi,years=T,plans=[q['plan'] for q in checks],
              steps=sum(q['steps'] for q in checks),native_decisions=len(leaves),
              origin=g.sha(first),proof=g.sha(file),engine=g.pin.verify())
    generic='LocalChange'
    statement=f'''module
public import LocalChange
import Mathlib.Tactic.NormNum
import {before}
import {after}

public section
namespace LocalTransfer
open SS9 SS9L

@[expose] noncomputable def origin : State 3 := localInitial (decode (include_str "left.txt"))

theorem nearby (x₀ : State 3) (box : ‖x₀ - origin‖ ≤ 1/10^32) : Size.Detailed x₀ {T} := by
  have H := Restart.detailed {before}.valid {after}.valid rfl rfl rfl (by decide) x₀ box
  norm_num at H
  exact H

theorem at_origin : Size.Detailed origin {T} := nearby origin (by simp)

#print axioms nearby
#print axioms at_origin
end LocalTransfer
end
'''
    lean=left.lean
    files=[m+s for m in (generic,name) for s in ('.lean','.olean','.log')]+['left.txt']
    if not a.audit:
        root.mkdir(parents=True,exist_ok=False)
        log,_=b.compile_module(lean,root,generic,file.read_text(),{},False)
        g.need(not log.strip(),'unexpected diagnostic '+log[:200])
        shutil.copyfile(first,root/'left.txt')
        log,stats=b.compile_module(lean,root,name,statement,
                                  {**art,generic:root/(generic+'.olean')},False)
        b.check_log(log,targets,leaves)
        (root/'setup.json').unlink()
        b.dump(root/'record.json',dict(plan=plan,stats=stats,files={f:g.sha(root/f) for f in files}))
    r=json.loads((root/'record.json').read_bytes())
    g.need(r['plan']==plan and r['files']=={f:g.sha(root/f) for f in files},'changed proof records')
    g.need(g.sha(root/'left.txt')==plan['origin'] and (root/(name+'.lean')).read_text()==statement
           and g.sha(root/(generic+'.lean'))==plan['proof'],'wrong statement')
    b.check_log((root/(name+'.log')).read_text(),targets,leaves)
    fresh=f'''module
import LocalTransfer
open SS9 SS9L
example (x : State 3) (box : ‖x - LocalTransfer.origin‖ ≤ 1/10^32) :
    Size.Detailed x {T} := LocalTransfer.nearby _ box
example : Size.Detailed LocalTransfer.origin {T} := LocalTransfer.at_origin
#print axioms LocalTransfer.nearby
#print axioms LocalTransfer.at_origin
'''
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(lean,Path(work),'VerifyTransfer',fresh,
                         {m:root/(m+'.olean') for m in (name,generic)},False)
        b.check_log(log,targets,leaves)
    print(json.dumps({**plan,'axioms':b.digest(log.encode()),'import_stats':stats}),flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('engine',type=Path)
    a.add_argument('before',type=Path)
    a.add_argument('after',type=Path)
    a.add_argument('out',type=Path)
    a.add_argument('--audit',action='store_true')
    run(a.parse_args())
