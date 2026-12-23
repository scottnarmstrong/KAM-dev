"""Connect the public orbit theorem to the published decimals and five shells.

This uses only the completed proof objects. It never loads an evaluator.
"""
from pathlib import Path
import argparse, sys, re, json, os, tempfile, shutil
HERE=Path(__file__).resolve().parent

def apply(archive,proofs,target,formal):
    sys.path.insert(0,str(formal/"k47"))
    from certify import b,run,check,check_axioms
    check(b.FORMAL==formal,"different Lean tree")
    plan=json.loads((proofs/"plan.json").read_text())
    check(not plan["start"],"an anchored proof is required")
    hi=plan["stop"]
    run(archive,proofs,0,hi,plan["unit"],plan["trim"],True)
    base=proofs/"K47Certified"
    result=json.loads((base/"record.json").read_text())
    leaves=result["leaves"]
    table=(HERE/"Table7.lean").read_text()
    raw=(HERE.parents[1]/"exoplanets/kepler47/table7.txt").read_text()
    values=[x.lower() for row in raw.splitlines() if row and row[0]!="#" for x in row.split()[1:]]
    check(len(values)==35 and re.findall(r"-?\d\.\d+e-\d\d",table)==values,
          "Lean table and transcription")
    inputs={"K47Certified":base/"K47Certified.olean"}
    body=f"""module
public import Shells
import K47Certified

public section
namespace K47Five
open K47 K47N

theorem at_table : FiveBodies Table7.state ({hi}/1024) := by
  rw [Table7.at_epoch]
  exact K47Certified.epoch.five

theorem nearby (x : State 3) (box : ‖x - Table7.state‖ ≤ 1/10^24) :
    FiveBodies x ({hi}/1024) := by
  rw [Table7.at_epoch] at box
  exact (K47Certified.orbit x box).five

#print axioms at_table
#print axioms nearby
end K47Five
end
"""
    targets=["K47Five.at_table","K47Five.nearby"]
    audit=f"""module
import K47Five
open K47 K47N

example : FiveBodies Table7.state ({hi}/1024) := K47Five.at_table
example (x : State 3) (box : ‖x - Table7.state‖ ≤ 1/10^24) :
    FiveBodies x ({hi}/1024) := K47Five.nearby x box

#print axioms K47Five.at_table
#print axioms K47Five.nearby
"""
    check(not target.exists(),"use a fresh directory")
    lean=b.toolchain()[0]
    target.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as temp:
        dest=Path(temp)/"stage"
        dest.mkdir()
        timing={}
        for mod,source in (("Table7",table),("Shells",(HERE/"Shells.lean").read_text()),
                           ("K47Five",body),("FiveImport",audit)):
            imports={k:v for k,v in inputs.items() if k!="K47Certified" or mod=="K47Five"}
            log,stamp=b.compile_module(lean,dest,mod,source,imports,False)
            if mod in ("K47Five","FiveImport"):
                check_axioms(log,targets,leaves)
            else:
                check(not log.strip(),log[:600])
            inputs[mod]=dest/(mod+".olean")
            timing[mod]=stamp
            print("Passed",mod,stamp,flush=True)
        keep={m+e for m in timing for e in (".lean",".log",".olean")}
        for f in dest.iterdir():
            if f.name not in keep:f.unlink()
        b.dump(dest/"record.json",dict(files={f:b.sha(dest/f) for f in keep},
          plan=b.sha(proofs/"plan.json"),imported=result["files"]["K47Certified.olean"],
          steps=result["n"],ticks=hi,decisions=len(leaves),timing=timing))
        dest.rename(target)
    print("Verified original 35 entries and five disjoint shells",hi,"ticks,",len(leaves),
          "native decisions, no new assumptions",flush=True)

if __name__=="__main__":
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive",type=Path)
    p.add_argument("proofs",type=Path)
    p.add_argument("target",type=Path)
    p.add_argument("--formal",type=Path,default=HERE.parent)
    a=p.parse_args()
    apply(*(v.resolve() for v in (a.archive,a.proofs,a.target,a.formal)))
