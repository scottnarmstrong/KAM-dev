"""Check the exact milestone join expressions with interval proofs as hypotheses.

Use a trusted sparse or production kit. No trajectory inputs are certified here.
"""
import argparse
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

if __package__:
    from . import milestone as m
else:
    import milestone as m


def spans(plan):
    return [p for stage in plan["stages"] for p in stage["roots"]]


def confirm(plan,k):
    """Match the residual groups to the production grid and compact slot addresses."""
    import compact
    rows = [json.loads(s) for s in m.CALENDAR.read_text().splitlines()]
    end = 0
    for stage in plan["stages"]:
        i = stage["stage"]
        layout = k.layout(i)
        m.need(k.report(i)==rows[i] and stage["first_year"]==end,"stage")
        for a,b in stage["roots"]:
            s = (a*k.TICK,b*k.TICK)
            level,slot = compact.address(layout,s)
            m.need(a==end and a<b and 0<=slot<stage["slots"][level] and
                   s in [span for span,children in compact.group(layout,level,slot)],
                   "root outside this schedule")
            end = b
        m.need(end==stage["through_year"],"end of stage")
    m.need(end==plan["years"],"wrong final date")


def generate(k,grid):
    """Use the production join and finish terms on formal paths with shared nodes."""
    import implication
    pairs = spans(grid)
    parts = [SimpleNamespace(lo=k.TICK*a,hi=k.TICK*b) for a,b in pairs]
    split = sum(b<=k.CHANGE for a,b in pairs)
    j = len(parts)
    stop = grid["years"]
    finish = k.g.finish(k.g.SEAM if split<j else 0,stop*k.TICK)
    body = finish.split("theorem nearby")[1].split(" := by\n")[1].split("\ntheorem epoch")[0]
    for a,z in [(0,split)]+([(split,j)] if split<j else []):
        key = k.g.module(parts[a].lo,parts[z-1].hi)+".valid"
        m.need(body.count(key)==1,"incorrect final path")
        body = body.replace(key,implication.group(parts,a,z))
    m.need(".valid" not in body,"missing path premise")
    args = "\n".join(f"    (h{i} : Size.Part {k.TICK*a} {k.TICK*b} (n {i}) "
                     f"(a.enter {a}) (a.exit {b}))" for i,(a,b) in enumerate(pairs))
    return f'''/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Annual
import Mathlib.Tactic.NormNum

/-!
# Conditional composition for year {stop}

Each path below still requires its own computed proof.
-/
public section
namespace Milestone
open SS9 SS9L SS9L.Annual

theorem ofParts (a : Schedule) (n : ℕ → ℕ)
{args}
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Size.Detailed x₀ {stop} := by
{body.strip(chr(10))}

theorem ofYears (a : Schedule) (ok : ∀ y < {stop}, a.ready y)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Size.Detailed x₀ {stop} := by
  simpa only [Nat.cast_ofNat] using a.covered {stop} (by decide) (by decide) ok x₀ box

end Milestone
end
'''


def run(args):
    kit = args.kit.resolve(strict=True)
    sys.path.insert(0,str(kit/"tools"))
    import implication as k
    m.need(k.KIT==kit, "wrong kit")
    engine = k.g.pin.verify()
    plan = m.plan(args.year)
    confirm(plan,k)
    goals = ["Milestone.ofParts","Milestone.ofYears"]
    preliminary = ["SS9L.Annual."+s for s in ("Schedule.covered","million","fallback")]
    rules = kit/"tools/Annual.lean"
    source = generate(k,plan)+k.prints(goals)
    header = rules.read_text()+k.prints(preliminary)
    commands = "module\nimport Milestone\n"+k.prints(goals)
    lean,version = k.b.toolchain()
    out = args.output.resolve()
    out.mkdir()
    with tempfile.TemporaryDirectory() as work:
        d = Path(work)
        objs = {}
        results = {}
        for name,text,names in (("Annual",header,preliminary),("Milestone",source,goals),
                                ("ImportMilestone",commands,goals)):
            log,stats = k.b.compile_module(lean,d,name,text,objs,False)
            k.b.check_log(log,names,[])
            objs[name] = d/(name+".olean")
            results[name] = dict(source=k.b.digest(text.encode()),object=k.sha(objs[name]),
                                 assumptions=k.b.digest(log.encode()),stats=stats)
            (out/(name+"-assumptions.txt")).write_text(log)
            if name!="Annual":
                (out/(name+".txt")).write_text(text)
    m.need(engine==k.g.pin.verify(),"changed engine")
    record = dict(status="conditional",years=args.year,parts=spans(plan),goals=goals,
                  engine=engine,lean=version,driver=k.sha(Path(__file__)),
                  rules=k.sha(rules),assembly=k.sha(kit/"tools/implication.py"),
                  planner=k.sha(Path(m.__file__)),results=results)
    k.b.dump(out/"conditional.json",record)
    print("Conditional join verified for",len(record["parts"]),"inputs through year",args.year)
    print("The annual numerical hypotheses remain to be checked.")


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("year",type=int)
    p.add_argument("kit",type=Path)
    p.add_argument("output",type=Path)
    run(p.parse_args())
