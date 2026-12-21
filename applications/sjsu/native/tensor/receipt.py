#!/usr/bin/env python3
"""Verify the stored proof sources and timings, optionally against a fresh replay."""
from __future__ import annotations

import argparse
from dataclasses import asdict
import hashlib
from pathlib import Path
import math
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import batch
import generate
import inputs
from generate import Span
from runtime import Runtime, get, need, sha
import plan

FIRST = [Span("1000", s, 0, 128) for s in "FB"]
ROOT = generate.union(*FIRST)
DATES = (300000000, 372225000, 381950000, 387000000)
LATE = [Span("1000", "F", y*4, y*4+32) for y in DATES]
EXAMPLE = HERE / "example"


def late_pins():
    data = get(HERE.parent / "bench/late-inputs.json")
    rows = (EXAMPLE / "late.txt").read_text(encoding="ascii").splitlines()
    need(len(data) == 4 and len(rows) == 48, "late inputs")
    for k, (p, y) in enumerate(zip(data, DATES, strict=True)):
        need(p["side"] == "F" and p["year"] == y, "late date")
        tick = p["start"]
        cell = inputs.encode(int(z) for r in rows[12*k:12*k+12] for z in r.split())
        yield inputs.Pin(plan.pack(tick[:12]+[v*5//8 for v in tick[12:]]), cell)


def output(row):
    return inputs.Pin(plan.pack(row["stop"]), inputs.encode(row["chart"]))


def verify():
    receipt = get(EXAMPLE / "records.json")
    cpu = [0., 0., 0.]
    pins = [inputs.example("F"), inputs.example("B"), *late_pins()]
    need(len(receipt["segments"]) == 6 and len(receipt["diagnostics"]) == 6, "sample count")
    for index, (span, x, r, d) in enumerate(zip(FIRST+LATE, pins, receipt["segments"],
                                              receipt["diagnostics"], strict=True)):
        y = output(r)
        need(r["span"] == asdict(span) and r["pins"] == [x.digest(), y.digest()], "endpoints")
        need(d["span"] == asdict(span) and d["table"] == x.digest(), "diagnostics")
        need(d["scale"] == ([15, 16] if index < 2 else [10, 16]), "wrong frame scaling")
        code = generate.leaf(span, x, y).encode()
        need(hashlib.sha256(code).hexdigest() == r["proof"], "different source")
        if index < 2:
            need(code == (EXAMPLE / (span.side + ".lean.in")).read_bytes(), "leaf source")
        for i, key in enumerate(("first", "second", "lean")):
            t = r["time"][key]["cpu"]
            need(0 < t < math.inf and d["recheck"][key] == t, "sample time")
            if index < 2:
                cpu[i] += t
    code = generate.root(*FIRST).encode()
    need(code == (EXAMPLE / "Result.lean.in").read_bytes(), "conclusions")
    need(hashlib.sha256(code).hexdigest() == receipt["root"]["proof"], "root source")
    report = EXAMPLE / "assumptions.txt"
    need(sha(report) == receipt["root"]["report"], "root report")
    batch.check_report(report, ROOT, 128)
    join = receipt["root"]["time"]["lean"]["cpu"]
    need(0 < join < math.inf, "join time")
    hours = sum(cpu)*8000000000/256/3600
    print(f"Two directions of 128 quarters, first proposal {cpu[0]:.6f}, "
          f"second {cpu[1]:.6f}, Lean {cpu[2]:.6f}, final join {join:.6f} CPU s.")
    print(f"At the same cost per step, {hours:,.0f} CPU hours for both directions at "
          "one billion years. Excludes joins, fitting, checkpoints, retries and audit.")
    return receipt


def match(folder, s, r):
    actual = get(folder / s.tag / "record.json")
    need(actual["pins"] == r["pins"] and actual["proposals"] == r["proposals"], "inputs")
    need(actual["source"]["Proof.lean"] == r["proof"] and
         actual["source"]["report.log"] == r["report"], "different claim or dependencies")


def replay(rt, folder, receipt, samples):
    if samples:
        for i, (s, x) in enumerate(zip(LATE, late_pins(), strict=True)):
            batch.leaf(rt, folder, s, x)
            batch.audit(rt, folder, s, regenerate=True)
            match(folder, s, receipt["segments"][i+2])
            print("Isolated proposal checked", s.tag, flush=True)
    else:
        cost = batch.audit(rt, folder, ROOT, regenerate=True)
        for i, s in enumerate(FIRST):
            match(folder, s, receipt["segments"][i])
        match(folder, ROOT, receipt["root"])
        print("Matched the epoch sources, proposals, endpoints and exact dependencies", cost)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--runtime", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--samples", action="store_true", help="check the four separate later segments")
    args = p.parse_args()
    saved = verify()
    if args.runtime is not None or args.out is not None or args.samples:
        need(args.runtime is not None and args.out is not None, "pass both --runtime and --out")
        replay(Runtime(args.runtime, audit=True), args.out.resolve(), saved, args.samples)
