#!/usr/bin/env python3
"""Check the cluster arithmetic and reject altered comparison records. No Lean jobs."""
from __future__ import annotations

import copy
import heapq
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import blocks
import budget
import preparation
import symmetric
from engine import need
from plan import Shape


def rejected(f):
    try:
        f()
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


def schedule(count, capacity, group, workers):
    elapsed = 0
    tasks = 0
    arrays = 0
    for start in range(0, count, group*capacity):
        arrays += 1
        launch = [0]*min(workers, capacity)
        for job in range(start, min(start+group*capacity, count), group):
            heapq.heapreplace(launch, launch[0] + min(group, count-job))
            tasks += 1
        elapsed += max(launch)
    return arrays, tasks, elapsed


def test_arithmetic():
    for length in (10, 100, 1000, 10000):
        for workers, capacity, group, limit in [(256, 1000, 1, 150), (64, 87, 4, 12),
                                                (43, 20, 33, 87), (8192, 40000, 70, 127)]:
            if length > 100 and group < 33:
                continue
            p = budget.project(length, 360, workers=workers, efficiency=.75,
                               capacity=capacity, group=group, throttle=limit)
            expected = schedule(800*length, capacity, group, min(workers, limit))
            need(expected == (p["arrays"], p["tasks"], p["serial_block_times"]), "array shape")
            need(math.isclose(p["array_wall_hours"], expected[2]/7.5), "wall hours")
            need(p["ideal_wall_hours"] <= p["array_wall_hours"], "faster than ideal")
            need(p["cpu_hours"] == length*80, "both directions")
            need(p["later_stage_slots"] == Shape(length, 400*length).jobs[1:], "fanout")
    rejected(lambda: budget.project(10, -1))
    rejected(lambda: budget.project(10, math.nan))
    rejected(lambda: budget.project(10, 1, workers=0))
    rejected(lambda: budget.project(10, 1, efficiency=1.1))
    rejected(lambda: budget.project(10, 1, throttle=0))
    rejected(lambda: budget.project(10, 1, group=-1))
    rejected(lambda: budget.project(10001, 360))


def test_setup():
    for blocks, group, capacity, passes in [(1, 8, 1000, 3), (790, 1, 1000, 3),
                                              (40000, 13, 150, 2), (400000, 32, 438, 4)]:
        model = preparation.estimate(blocks, 18, 110, passes, 256, capacity, group, 140)
        arrays, _, waves = schedule(blocks, capacity, group, 140)
        need(model["parallel_steps"] == waves*(passes+1), "wrong number of passes")
        need(model["proposal_arrays"] == arrays*(passes+1), "wrong correction array count")
        need(math.isclose(model["serial_continuation_cpu_hours"], blocks/200), "serial cost")
        need(math.isclose(model["pilot_cpu_hours"], blocks*2500*110/3.6e9), "pilot units")
        need(math.isclose(model["correction_wall_hours"], waves*(passes+1)/140), "wall time")
    rejected(lambda: preparation.estimate(3, 10, 0, 2, 1))
    rejected(lambda: preparation.estimate(-1, 10, 10, 1, 10))
    rejected(lambda: preparation.estimate(3, 19, 110, 0, 4))


def test_records():
    data = blocks.calibration()
    for n in blocks.SIZES:
        orig = data[str(n)]
        for field in ("root", "reports", "leaves"):
            changed = copy.deepcopy(orig)
            changed["c"][field] = []
            rejected(lambda: blocks.check(n, changed))
        changed = copy.deepcopy(orig)
        changed["c"]["leaves"][0]["generator"] = 0
        rejected(lambda: blocks.check(n, changed))
        for method in blocks.METHODS:
            est = budget.estimate(n, method, None)
            timing = sum(t["cpu"] for t in orig[method]["leaves"])
            hrs = timing * 800*n / (3600*len(orig[method]["leaves"]))
            need(math.isclose(est["cpu_hours"], hrs), "wrong CPU extrapolation")


def test_symmetric():
    data = symmetric.calibration()
    for n in (10, 100):
        orig = data[str(n)]
        for field in ("root", "reports", "leaves"):
            changed = copy.deepcopy(orig)
            changed["symmetric"][field] = []
            rejected(lambda: symmetric.check(n, changed))
        for field in ("generator", "lean", "witness"):
            changed = copy.deepcopy(orig)
            changed["symmetric"]["leaves"][0][field] = 0
            rejected(lambda: symmetric.check(n, changed))
        est = budget.estimate(n, "c-symmetric", None)
        seconds = sum(t["cpu"] for t in orig["symmetric"]["leaves"])
        need(math.isclose(est["cpu_hours"], seconds*400*n/3600), "symmetric projection")
    for n in (1000, 10000):
        rejected(lambda: budget.estimate(n, "c-symmetric", None))
        need(budget.estimate(n, "c-symmetric", 90)["cpu_hours"] == 20*n, "override")


if __name__ == "__main__":
    test_arithmetic()
    test_setup()
    test_records()
    test_symmetric()
    print("PASS array arithmetic, measured samples, timing and rejection cases")
