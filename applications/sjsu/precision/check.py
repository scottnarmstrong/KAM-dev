#!/usr/bin/env python3
"""Check the two public receipts or apply the changed radius to one saved proof.

The default mode checks only reproducible metadata. --lean checks the analytic
implications. Only --apply with the corresponding proof.olean instantiates one.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "native"))
from engine import need, sha
import plan
import render
import reports

HERE = Path(__file__).resolve().parent
PINS = {
    7: "91594ca5fef28d4c3c30c34f925010bca50c6d221facc7d2a0c8350baf021718",
    8: "091a6288bffeed844a96e72f9e6a8878dc66129a6d8d0cefb4808294027222bf",
}
PREFIX = {7: "TenMillion", 8: "HundredMillion"}
STANDARD = ["propext", "Classical.choice", "Quot.sound"]


def receipt(e):
    path = HERE.parent / "conditioning" / "results" / f"proof_1e{e}.json"
    need(sha(path) == PINS[e], "unexpected receipt")
    d = json.loads(path.read_text())
    shape = plan.Shape(length=1000, count=10**e // 2500, method="c", batched=True)
    tag, code, claims = render.conclusions(shape.length, shape.ticks)
    need(d["statement"] == tag and d["years_each_way"] == 10**e, "unexpected duration")
    need(d["theorems"]["physical"] == f"Region {shape.ticks} (1/10^31)", "wrong box")
    need(
        f"theorem checked : Both (long Giga.billion) {shape.ticks} :=" in code,
        "unexpected path premise",
    )
    need(
        hashlib.sha256(code.encode()).hexdigest() == d["sha256"]["Proof.lean"],
        "final source differs",
    )
    need(
        d["records"]
        == dict(blocks=shape.jobs[0], joins_and_final=sum(shape.jobs[1:]), missing=0, failed=0),
        "different join tree",
    )
    need(
        d["axioms"]
        == dict(standard=STANDARD, compiled_decisions=shape.jobs[0], reports=len(claims)),
        "unexpected assumption counts",
    )
    # Reconstruct the expected text. No recorded proof or audit log is read.
    names = sorted(
        render.root_of(render.label(side, start, start + shape.unit))
        for side in "FB"
        for start in range(0, shape.ticks, shape.unit)
    )
    row = ",\n ".join(STANDARD + names).encode()
    report = hashlib.sha256()
    for claim in claims:
        report.update(f"'{tag}.{claim}' depends on axioms: [".encode())
        report.update(row)
        report.update(b"]\n")
    need(report.hexdigest() == d["sha256"]["report.log"], "expected axiom log differs")
    print(
        f"10^{e} years each way: matched final source and expected axiom log,"
        f" {shape.jobs[0]} compiled decisions",
        flush=True,
    )
    return d, shape


def compile_module(work, name, source, imports):
    src = work / (name + ".lean")
    obj = work / (name + ".olean")
    log = work / (name + ".log")
    setup = work / (name + ".json")
    src.write_text(source)
    setup.write_text(
        json.dumps(
            dict(
                name=name,
                isModule=True,
                plugins=[],
                dynlibs=[],
                options={},
                importArts={m: [[str(p.resolve())], []] for m, p in imports.items()},
            )
        )
    )
    # Stay in the caller's validated Lake environment. Never load a native evaluator.
    with log.open("wb") as stream:
        result = subprocess.run(
            [
                "lean",
                "-j1",
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                "-R",
                str(work),
                "-o",
                str(obj),
                "--setup=" + str(setup),
                str(src),
            ],
            stdout=stream,
            stderr=subprocess.STDOUT,
        )
    if result.returncode:
        with log.open() as stream:
            raise RuntimeError(stream.read(1500))
    return obj, log


def analytic(work, name, claims):
    obj, log = compile_module(work, name, (HERE / (name + ".lean")).read_text(), {})
    expected = [f"'{claim}' depends on axioms: [{', '.join(STANDARD)}]" for claim in claims]
    need(log.read_text().splitlines() == expected, "unexpected Lean report for " + name)
    print(f"{name} passed with the three standard axioms", flush=True)
    return obj


def result_source(e, root, apply):
    label = PREFIX[e]
    name = "Precision" + label
    ticks = 4 * 10**e
    extra = f"import {root}\n" if apply else ""
    premise = "" if apply else f" (checked : Both (long Giga.billion) {ticks})"
    term = root + ".checked" if apply else "checked"
    return (
        name,
        f"""/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ShortPlan
{extra}
/-! Apply the shorter horizon budget for 10^{e} years in both directions. -/
public section
noncomputable section
namespace {name}
open SJSUFeed SJSUReplay

theorem physical{premise} : Region {ticks} (108/10^{24 + e}) :=
  SJSUFeed.{label}.wider {term}

#print axioms physical
end {name}
end
end
""",
    )


def run(work, records, apply, root):
    analytic(work, "ShortBox", ["SJSUAnalysis.PlanarModel.short_box"])
    analytic(
        work,
        "PhysicalGrid",
        ["SJSUAnalysis.PlanarModel." + t for t in ("uranus_interval", "grid_gap", "excludes_grid")],
    )
    obj = analytic(
        work,
        "ShortPlan",
        [f"SJSUFeed.{label}.{t}" for label in PREFIX.values() for t in ("fit", "wider")],
    )
    for e, (d, shape) in records.items():
        name, code = result_source(e, d["statement"], apply == e)
        imports = {"ShortPlan": obj}
        if apply == e:
            imports[d["statement"]] = root
        _, log = compile_module(work, name, code, imports)
        if apply == e:
            need(sha(root) == d["sha256"]["proof.olean"], "saved proof changed")
            reports.check(log, name, ["physical"], shape, shape.part(shape.depth + 1, 0))
            print(f"Applied production proof for 10^{e} years. All compiled assumptions matched.")
        else:
            expected = f"'{name}.physical' depends on axioms: [{', '.join(STANDARD)}]"
            need(log.read_text().splitlines() == [expected], "unexpected implication assumptions")
            print(f"Re-imported 10^{e} implication. The checked traces remain a premise.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true", help="check the public implications")
    mode.add_argument("--apply", type=int, choices=[7, 8], help="use one saved production proof")
    p.add_argument("--root", type=Path, help="original final proof.olean, required with --apply")
    p.add_argument("--out", type=Path, help="new directory for generated sources, objects and logs")
    a = p.parse_args()
    if (
        bool(a.apply) != bool(a.root)
        or (a.apply and not a.out)
        or (a.out and not (a.lean or a.apply))
    ):
        p.error("--apply requires --root and --out together. --lean optionally accepts --out.")
    records = {e: receipt(e) for e in PINS}
    if not (a.lean or a.apply):
        print("Metadata only. No Lean proof checked.")
        return
    if a.apply:
        need(sha(a.root) == records[a.apply][0]["sha256"]["proof.olean"], "wrong final proof")
    if a.out:
        work = a.out.resolve()
        work.mkdir(parents=True, exist_ok=False)
        run(work, records, a.apply, a.root)
    else:
        with tempfile.TemporaryDirectory() as work:
            run(Path(work), records, None, None)


if __name__ == "__main__":
    main()
