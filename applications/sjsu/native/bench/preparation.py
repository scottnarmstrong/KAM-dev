#!/usr/bin/env python3
"""Scenario for preparing checkpoint data on one side of the epoch. No job submission."""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/"checkpoints")]
from budget import batch_rounds
from arrays import jobs
from engine import need


def estimate(blocks, seconds, pilot_us, passes, workers, capacity=1000, group=8,
             throttle=256, efficiency=.70):
    """Match the arrays in checkpoints/arrays.py. Count the initial derivative pass."""
    need(all(type(v) is int and v > 0 for v in (blocks, passes, workers, capacity, group, throttle)),
         "expected positive integer counts")
    need(0 < efficiency <= 1, "efficiency must be in (0,1]")
    need(all(math.isfinite(x) and x > 0 for x in (seconds, pilot_us)),
         "supply positive CPU timings for the pilot and a block")
    arrays = rounds = 0
    tasks = (blocks-1)//group + 1
    for kind, step, offset, n in jobs(tasks, passes, capacity):
        if kind == "job":
            arrays += 1
            remaining = min(n*group, blocks-offset*group)
            rounds += batch_rounds(remaining, group, min(workers, throttle, n))
    pilot = blocks*2500*pilot_us/3.6e9
    series = blocks*seconds/3600
    cpu = series*(passes+1)
    elapsed = rounds*seconds/(efficiency*3600)
    need(0 < pilot+cpu < math.inf and 0 < elapsed < math.inf, "time outside numeric range")
    return dict(blocks_to_propose=blocks, new_years=2500*blocks, passes_including_initial=passes+1,
                pilot_cpu_hours=pilot, proposal_arrays=arrays, parallel_steps=rounds,
                correction_cpu_hours=cpu, combined_cpu_hours=pilot+cpu,
                pilot_wall_hours=pilot/efficiency, correction_wall_hours=elapsed,
                combined_wall_hours=pilot/efficiency+elapsed,
                serial_continuation_cpu_hours=series)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--blocks", required=True, type=int, help="new 2,500-year blocks on one side")
    p.add_argument("--seconds", required=True, type=float, help="CPU seconds per C/GMP block")
    p.add_argument("--pilot-us", required=True, type=float, help="pilot CPU microseconds per year")
    p.add_argument("--passes", required=True, type=int, help="corrections after the initial pass")
    p.add_argument("--workers", required=True, type=int)
    p.add_argument("--capacity", type=int, default=1000)
    p.add_argument("--group", type=int, default=8)
    p.add_argument("--throttle", type=int, default=256)
    p.add_argument("--efficiency", type=float, default=.70)
    args = vars(p.parse_args())
    try:
        result = estimate(**args)
    except ValueError as exc:
        p.error(str(exc))
    print(json.dumps({"assumptions": args, "one_direction": result,
                      "excluded": "fitting, serial merges, queues, startup, I/O and Lean proofs"},
                     indent=2))
