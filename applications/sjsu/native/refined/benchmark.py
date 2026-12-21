#!/usr/bin/env python3
"""Compare Rust/C and Lean with two sources of inverse-cube coefficients."""
from __future__ import annotations

import argparse
import math
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "bench"))
import blocks
from blocks import plan, jobs
from engine import Engine, get, need, put, sha
import refined
import render

KEYS = ("batched", "refined")
YEARS = 2500
DESIGN = 10000
ORDER = [(k, 0) for k in KEYS]+[(k, 1) for k in reversed(KEYS)]


def shape(kind):
    need(kind in KEYS, "unknown test")
    return plan.Shape(DESIGN, 1, method="c", batched=kind == "batched", refined=kind == "refined")


def open_run(e, work, kind):
    home = work / kind
    target = shape(kind)
    if not home.exists():
        with tempfile.TemporaryDirectory() as tmp:
            files = {s: Path(tmp) / s for s in "FB"}
            for side, dest in files.items():
                dest.write_bytes(blocks.table(DESIGN, side))
            return plan.prepare(home, e, target, files)
    p = plan.Plan(home, audit=True)
    identity = refined.attach(e, audit=True).key if target.refined else e.key
    need(p.shape == target and p.engine.key == identity, "incompatible plan")
    return p


def collect(runs):
    data = dict(settings=DESIGN, years_each_way=YEARS, tables=blocks.expected(DESIGN))
    shared = {}
    for kind in KEYS:
        p = runs[kind]
        need(p.shape == shape(kind) and p.engine.data["with_rust"], "wrong flags")
        report = jobs.status(p.home, audit=True)
        need(report["compiled_decisions"] == 2, "wrong proof size")
        rows = []
        for side in "FB":
            need(sha(p.home / (side+".bin")) == data["tables"][side], "wrong inputs")
        for stage, slot, part in jobs.records(p.shape):
            path = p.folder(part)
            entry = get(path / "record.json")
            src = (path / "Proof.lean").read_text(encoding="utf-8")
            tag = entry["name"]
            if stage == 0:
                # The two internal segment predicates differ. Check the same literal endpoints.
                same = src.split("namespace "+tag+"\n")[1].split("private ")[0]
            else:
                # The last five theorem statements, including the physical half-width, agree.
                same = src.split("theorem physical : ")[1].split(" :=")[0] + \
                    src.split("theorem exactOrbit :")[1]
            value = (same, entry["files"]["report.log"])
            need(shared.setdefault(tag, value) == value, "wrong endpoints, claims or assumptions")
            rows.append(dict(name=tag, cpu=entry["cpu"], generator=entry["generator"]["cpu"],
                             compiler=entry["compiler"]["cpu"], witness=entry["witness"],
                             report=entry["files"]["report.log"], source=entry["files"]["Proof.lean"]))
        data[kind] = rows
    return data


def check(data):
    need((data["settings"], data["years_each_way"], data["tables"]) ==
         (DESIGN, YEARS, blocks.expected(DESIGN)), "duration or tables")
    result = []
    for kind in KEYS:
        rows = data[kind]
        s = shape(kind)
        need(len(rows) == 3, "missing proof")
        for r, (stage, _, part) in zip(rows, jobs.records(s), strict=True):
            need(r["name"] == s.tag(part), "wrong job")
            need(0 < r["compiler"] <= r["cpu"] < math.inf and
                 r["cpu"] == r["generator"]+r["compiler"], "cost")
            if stage == 0:
                need(r["generator"] > 0 and len(r["witness"]) == 64, "missing proposal")
                x = blocks.table(DESIGN, part.side)
                a, b = [plan.unpack(x[j:j+plan.ROW]) for j in (0, plan.ROW)]
                _, text = render.leaf(DESIGN, part.side, 0, s.ticks, a, b, "c",
                                      batched=s.batched, refined=s.refined)
            else:
                need(r["generator"] == 0 and r["witness"] is None, "unexpected proposal")
                _, text, _ = render.conclusions(DESIGN, s.ticks, refined=s.refined)
            need(plan.digest(text.encode()).hex() == r["source"], "different source")
        pair = sum(r["cpu"] for r in rows[:2])
        proposal = sum(r["generator"] for r in rows[:2])
        result.append((pair/2, proposal/2, rows[2]["cpu"]))
    for a, b in zip(data["batched"], data["refined"], strict=True):
        need(a["report"] == b["report"], "different dependencies")
        if a["witness"]:
            need(a["witness"] != b["witness"], "expected different polynomial inputs")
    return result


def display(data):
    result = check(data)
    for k, (total, proposal, join) in zip(KEYS, result, strict=True):
        print(f"{k}    mean block {total:.3f} CPU s    proposals {proposal:.3f}    "
              f"Lean {total-proposal:.3f}    one join {join:.3f}")
        print(f"  Projected block CPU hours for ten billion years each way "
              f"{total*8000000/3600:,.0f}")
    print(f"Change in CPU per block {result[1][0]/result[0][0]-1:+.2%}")
    print("Only the first 2,500 years each way were checked. Projections exclude checkpoint "
          "preparation, joins, retries, transfers and audit.")


def run(engine, work):
    e = Engine(engine, audit=True)
    need(e.data["with_rust"], "build with --with-rust --with-refined")
    runs = {k: open_run(e, work, k) for k in KEYS}
    for kind, j in ORDER:
        print("Checking", kind, "FB"[j], flush=True)
        row = jobs.run(runs[kind], 0, j)
        print(f"  CPU s {row['cpu']:.6f}", flush=True)
    for p in runs.values():
        jobs.run(p, 1, 0)
    data = collect(runs)
    display(data)
    put(work / "results.json", data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.engine or args.out:
        need(args.engine and args.out, "supply both --engine and --out to perform the comparison")
        run(args.engine, args.out.resolve())
    else:
        display(get(HERE / "timings.json"))
