#!/usr/bin/env python3
"""Check a larger physical region against a completed million-year plan or prefix."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import jobs
import render
from engine import HERE, PURE, need, put, sha
from plan import Plan

ALIGN = "SJSUNative.Alignment"
EXTRA = "_private." + ALIGN + ".0." + ALIGN + ".verified._native.native_decide.ax_1_1"


def source(n):
    need(type(n) is int and 1 <= n <= 400, "expected 1 through 400 complete pairs")
    years = n * 2500
    return f"SJSUNative.Region{years}", render.HEADER + f"""public import SJSUNative.Alignment
public import SJSUNative.Through{years}

/-!
Apply both starting-frame tests to the completed {years:,}-year proof in
each time direction. The volume and explicit displacement are measured
in physical coordinates at fixed masses.
-/

public section
noncomputable section
namespace SJSUNative.Region{years}
open SJSUDirections SJSUAnalysis SJSUAnalysis.PlanarModel
open SJSUReplay.Method SJSUPacked MeasureTheory

theorem physical {{x : Phase}} (hx : region x) :
    Result (2500*({n} : ℕ)) (fromPhysical l ν c x) :=
  overRegion Through{years}.completed Alignment.verified hx

theorem exampleOrbit : Result (2500*({n} : ℕ))
    (fromPhysical l ν c (center + shift witness)) :=
  atWitness Through{years}.completed Alignment.verified

theorem volume (m : Measure Phase) [m.IsAddHaarMeasure] :
    ENNReal.ofReal (111789 * 10^42) * m {{x | ‖x-center‖ ≤ 1/10^21}} ≤
      m {{x | Result (2500*({n} : ℕ)) (fromPhysical l ν c x)}} :=
  volumeBound Through{years}.completed Alignment.verified m

#print axioms physical
#print axioms exampleOrbit
#print axioms volume

end SJSUNative.Region{years}
end
"""


def reports(log, tag, claims, expected):
    rows = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^]]*)\]", log, re.S)
    need([k for k, _ in rows] == [tag + "." + name for name in claims],
         "missing, unexpected or misordered report for " + tag)
    for name, row in rows:
        names = [s.strip() for s in row.split(",")]
        need(len(names) == len(expected) and set(names) == expected, "assumptions of " + name)


def compile_region(engine, work, n, root, leaves):
    tag, code = source(n)
    need(len(leaves) == len(set(leaves)) == 2*n, "wrong list of blocks")
    first = jobs.source_file(work, ALIGN)
    first.parent.mkdir()
    first.write_bytes(jobs.source_file(HERE, ALIGN).read_bytes())
    proof = jobs.source_file(work, tag)
    proof.write_text(code, encoding="utf-8")
    initial, cost = engine.compile(work, ALIGN, {}, True)
    reports(initial, ALIGN, ["verified"], PURE | {"verified._native.native_decide.ax_1_1"})
    arts = {ALIGN: work / (ALIGN + ".olean"), f"SJSUNative.Through{2500*n}": root}
    log, join = engine.compile(work, tag, arts, False)
    reports(log, tag, ["physical", "exampleOrbit", "volume"],
            PURE | {EXTRA} | {render.root_of(leaf) for leaf in leaves})
    jobs.check_code(proof, code)
    need(sha(first) == sha(jobs.source_file(HERE, ALIGN)), "starting check changed")
    return dict(years_each_way=2500*n, compiled_decisions=2*n+1, module=tag, engine=engine.key,
                alignment=cost, join=join, inputs={k: sha(v) for k, v in arts.items()},
                sources={ALIGN: sha(first), tag: sha(proof)}, report=sha(work / (tag + ".log")),
                proof=sha(work / (tag + ".olean")))


def run(home, dest):
    plan = Plan(home, audit=True)
    s = plan.shape
    need(s.length == 1, "the region is for the original million-year plan only")
    final = s.part(s.depth + 1, 0)
    out = dest.resolve()
    need(not out.exists() and not out.is_relative_to(plan.engine.kam)
         and not out.is_relative_to(plan.engine.home) and not out.is_relative_to(home.resolve()),
         "choose a new destination outside the checkout, engine and plan")
    audit = jobs.status(home, audit=True)
    need(audit["key"] == plan.key and audit["conclusion"] == s.tag(final),
         "different plan during audit")
    root = plan.folder(final) / "proof.olean"
    digest = sha(root)
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent, prefix=".region-") as tmp:
        work = Path(tmp) / "proof"
        work.mkdir()
        record = compile_region(plan.engine, work, s.count, root, s.leaves(final))
        need(digest == sha(root) and jobs.status(home, audit=True) == audit, "plan changed")
        record["plan"] = plan.key
        (work / "setup.json").unlink()
        put(work / "record.json", record)
        need(not out.exists(), "destination appeared during check")
        work.rename(out)
    return record


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, help="existing audited plan from sjsu.py")
    p.add_argument("--dest", type=Path, help="new directory for the added proof and receipts")
    p.add_argument("--source", type=int, help="only print the Lean source for this many pairs")
    a = p.parse_args()
    jobs.check_code(jobs.source_file(HERE, source(1)[0]), source(1)[1])
    if a.source is not None:
        need(a.out is None and a.dest is None, "source mode needs only a pair count")
        print(source(a.source)[1], end="")
    else:
        need(a.out is not None and a.dest is not None, "specify --out and --dest")
        print(json.dumps(run(a.out, a.dest), sort_keys=True))


if __name__ == "__main__":
    try:
        cli()
    except (OSError, KeyError, ValueError) as exc:
        sys.exit("SJSU region check failed: " + str(exc))
