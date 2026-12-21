#!/usr/bin/env python3
"""Sample real stage-zero proof jobs from a prepared plan. Print scripts without submitting."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shlex
import statistics
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import jobs
from engine import get, need, sha
from plan import Plan, SIDES


def uniform(count, requested):
    """Include both extremes. Use each piece once in a shorter plan."""
    need(type(requested) is int and 2 <= requested <= 128, "choose 2 to 128 pieces per side")
    need(type(count) is int and count > 0, "positive piece count required")
    if count <= requested:
        return set(range(count))
    return {i*(count-1)//(requested-1) for i in range(requested)}


def select(plan, per_side, reports):
    """Optionally include pieces touching extrema found by the checkpoint diagnostics."""
    s = plan.shape
    common = uniform(s.count, per_side)
    indices = {side: common.copy() for side in SIDES}
    seen = set()
    for data in reports:
        side = data.get("side")
        need(side in ("F", "B") and side not in seen, "wrong or repeated side")
        seen.add(side)
        need(s.length != 1 and data.get("table") == plan.spec["inputs"][side+".bin"],
             "different checkpoint table")
        need(data.get("engine") == plan.engine.key and
             data.get("tool") == sha(HERE.parent/"checkpoints/Inspect.lean"),
             "different engine or diagnostic")
        for key, value in [("length", s.length), ("pieces", s.count),
                           ("unit", s.unit), ("rows", s.count+1)]:
            need(data.get(key) == value, "wrong diagnostic " + key)
        for key in ["frame_row", "proposed_inverse_row"]:
            i = data.get(key)
            need(type(i) is int and 0 <= i <= s.count, "invalid " + key)
            indices[side].update(j for j in (i-1, i) if 0 <= j < s.count)
    return sorted(2*k + SIDES.index(side) for side, rows in indices.items() for k in rows)


def script(plan, slots, throttle, capacity):
    """One bounded array. A fixed slot list is passed as arguments to the batch script."""
    need(type(throttle) is int and throttle >= 1, "choose positive concurrency")
    need(type(capacity) is int and 1 <= len(slots) <= capacity,
         "reduce the sample or increase the array capacity")
    need(sorted(set(slots)) == slots and 0 <= slots[0] and slots[-1] < plan.shape.jobs[0],
         "invalid sample")
    args = [HERE/"sample.sh", HERE.parent/"sjsu.py", plan.home, plan.key, *slots]
    positions = [f"{i}:{plan.shape.tag(plan.shape.part(0, n))}" for i, n in enumerate(slots)]
    return "\n".join([
        "#!/bin/bash", "set -euo pipefail",
        "# Sample only. The full arrays can reuse all successful job records.",
        *("# " + item for item in positions),
        'sbatch "$@" --ntasks=1 --cpus-per-task=1 --job-name=sjsu-sample ' +
        f"--array=0-{len(slots)-1}%{min(throttle, len(slots))} " +
        shlex.join(list(map(str, args))),
    ])


def audit(plan, slots):
    """Every selected leaf must pass the same checks as a leaf in the full proof."""
    rows = []
    for n in slots:
        part = plan.shape.part(0, n)
        record = jobs.verify(plan, part)
        rows.append(dict(slot=n, name=record["name"], side=part.side, piece=part.left,
                         cpu=record["cpu"], method=record["method"]))
    times = [r["cpu"] for r in rows]
    return dict(plan=plan.key, sampled=len(slots), total_pieces=plan.shape.jobs[0],
                mean_cpu_seconds=statistics.mean(times), max_cpu_seconds=max(times),
                records=rows, scope="Individual proof jobs only. No joins or orbit conclusion.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="already prepared proof plan")
    parser.add_argument("--per-side", type=int, default=4, help="number of equally spaced pieces")
    parser.add_argument("--rows", type=Path, action="append", default=[],
                        help="also sample neighbors of extrema in one diagnose.py row report")
    parser.add_argument("--throttle", type=int, default=8)
    parser.add_argument("--capacity", type=int, default=1000)
    parser.add_argument("--audit", action="store_true", help="require all selected records")
    a = parser.parse_args()
    p = Plan(a.out, audit=True)
    slots = select(p, a.per_side, [get(f) for f in a.rows])
    if a.audit:
        print(json.dumps(audit(p, slots), indent=2))
    else:
        print(script(p, slots, a.throttle, a.capacity))


if __name__ == "__main__":
    main()
