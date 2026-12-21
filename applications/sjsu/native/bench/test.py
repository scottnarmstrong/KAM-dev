#!/usr/bin/env python3
"""Check the cluster arithmetic and reject altered comparison records. No Lean jobs."""
from __future__ import annotations

import copy
import heapq
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import billion
import blocks
import budget
import late
import march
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
    for n, method in [(10000, "c"), (10, "rust"), (100, "direct"), (10000, "rust")]:
        key = method + "-symmetric"
        rejected(lambda: budget.estimate(n, key, None))
        need(budget.estimate(n, key, 90)["cpu_hours"] == 20*n, "override")
    rejected(lambda: budget.estimate(1000, "unknown", 120))


def test_refined():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "refined"))
    import benchmark
    original = benchmark.get(benchmark.HERE / "timings.json")
    for field in ("report", "source", "witness", "compiler", "generator"):
        edited = copy.deepcopy(original)
        edited["refined"][0][field] = "" if field in ("report", "source", "witness") else 0
        rejected(lambda: benchmark.check(edited))
    seconds = sum(row["cpu"] for row in original["refined"][:2])/2
    price = budget.estimate(10000, "rust-refined", None)
    need(math.isclose(price["cpu_hours"], seconds*8000000/3600), "refined projection")
    for n in (10, 100, 1000):
        rejected(lambda: budget.estimate(n, "rust-refined", None))


def test_batched():
    data = symmetric.grouped()
    for key, orig in data.items():
        n = int(key)
        for field in ("reports", "root", "leaves"):
            changed = copy.deepcopy(orig)
            changed["batched"][field] = []
            rejected(lambda: symmetric.check(n, changed, symmetric.GROUPED))
        for field in ("cpu", "generator", "lean", "witness"):
            changed = copy.deepcopy(orig)
            changed["batched"]["leaves"][0][field] = 0
            rejected(lambda: symmetric.check(n, changed, symmetric.GROUPED))
        changed = copy.deepcopy(orig)
        changed["proposer"] = "c-gmp"
        rejected(lambda: symmetric.check(n, changed, symmetric.GROUPED))
        s = budget.estimate(n, "rust-batched", None)
        seconds = sum(t["cpu"] for t in orig["batched"]["leaves"])
        need(math.isclose(s["cpu_hours"], seconds*400*n/3600), "batched projection")
        custom = budget.estimate(n, "rust-batched", 171)
        need(math.isclose(custom["cpu_hours"], 171*800*n/3600), "custom batched projection")
    need(set(map(int, data)) == set(blocks.SIZES), "all four settings")
    rejected(lambda: budget.estimate(11, "rust-batched", None))


def test_billion():
    d = billion.calibration()
    r = billion.summaries(d)
    need(set(r) == {"direct", "rust", "c"}, "wrong samples")
    for k in r:
        seconds = sum(v["cpu"] for v in d[k]["leaves"])
        price = budget.estimate(1000, k+"-symmetric", None)
        need(math.isclose(price["cpu_hours"], seconds*400000/3600), "wrong one billion projection")
        need(math.isclose(r[k]["hours"], price["cpu_hours"]), "calculator disagreement")
        for field in ("root", "reports", "leaves", "order", "join_cpu"):
            edit = copy.deepcopy(d)
            edit[k][field] = 0 if field == "join_cpu" else []
            rejected(lambda: billion.check(edit))
        for field in ("name", "cpu", "lean", "generator", "source", "witness"):
            edit = copy.deepcopy(d)
            edit[k]["leaves"][0][field] = -1
            rejected(lambda: billion.check(edit))
    for field in ("settings", "steps", "years_each_way", "table", "library"):
        edit = copy.deepcopy(d)
        edit[field] = 0
        rejected(lambda: billion.check(edit))
    for field in ("witness", "source"):
        edit = copy.deepcopy(d)
        edit["rust"]["leaves"][1][field] = "0"*64
        rejected(lambda: billion.check(edit))
    edit = copy.deepcopy(d)
    edit["rust"]["leaves"][0]["lean"] = math.inf
    edit["rust"]["leaves"][0]["cpu"] = math.inf
    rejected(lambda: billion.check(edit))
    for k in billion.KINDS:
        edit = copy.deepcopy(d)
        del edit[k]
        rejected(lambda: billion.check(edit))


def test_late():
    orig = late.get(late.HERE / "late.json")
    s = late.summarize(orig)
    need(math.isclose(s["saving_matched"],
         1 - (s["assisted"] + s["rust"])/(s["assisted"] + s["c"])), "generator accounting")
    for field in ("inputs", "library", "ticks", "rows", "settings"):
        d = copy.deepcopy(orig)
        d[field] = [] if field == "rows" else 0
        rejected(lambda: late.check(d))
    for field in ("order", "proofs", "report", "witness", "year", "target", "attempts", "size"):
        d = copy.deepcopy(orig)
        d["rows"][3][field] = "" if field in ("report", "witness") else 0 if field in (
            "year", "size") else []
        rejected(lambda: late.check(d))
    d = copy.deepcopy(orig)
    d["rows"][0]["attempts"][0]["first"] = "rust"
    rejected(lambda: late.check(d))
    d = copy.deepcopy(orig)
    d["rows"][2]["target"][0] += 1
    rejected(lambda: late.check(d))
    for key in ("direct", "assisted"):
        d = copy.deepcopy(orig)
        d["rows"][1]["proofs"][key]["source"] = "0"*64
        rejected(lambda: late.check(d))
        d = copy.deepcopy(orig)
        d["rows"][1]["proofs"][key]["cpu"] = math.nan
        rejected(lambda: late.check(d))


def test_march():
    m = late.get(late.HERE / "march.json")
    local = late.get(late.HERE / "late.json")
    proof = billion.calibration()
    short = march.scenario(m, local, proof, 1)
    more = march.scenario(m, local, proof, 3)
    for k in ("c", "rust"):
        need(math.isclose(more[k]["proposal_hours"] - short[k]["proposal_hours"],
                          2*800000*more[k]["frame"]/3600), "wrong pass accounting")
        need(math.isclose(more[k]["matched_cpu_hours"] - short[k]["matched_cpu_hours"],
                          2*800000*more[k]["frame"]/3600), "wrong combined projection")
    for passes in (0, -1, 2.5):
        rejected(lambda: march.scenario(m, local, proof, passes))
    for k in ("year", "target", "initial", "mode", "attempts"):
        changed = copy.deepcopy(m)
        changed["rows"][1][k] = []
        rejected(lambda: march.check(changed, local))
    wrong = copy.deepcopy(m)
    wrong["rows"][1]["attempts"][0]["c"] = math.inf
    rejected(lambda: march.check(wrong, local))
    wrong = copy.deepcopy(m)
    wrong["ticks"] += 1
    rejected(lambda: march.check(wrong, local))


if __name__ == "__main__":
    test_arithmetic()
    test_setup()
    test_records()
    test_symmetric()
    test_batched()
    test_refined()
    test_billion()
    test_late()
    test_march()
    print("PASS array arithmetic, measured samples, timing and rejection cases")
