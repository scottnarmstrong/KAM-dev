#!/usr/bin/env python3
"""Estimate the cost of the independent SJSU proof jobs. Never submit or run a job."""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import statistics
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import billion
import blocks
import symmetric
from engine import need
from plan import Shape
from slurm import batches

METHODS = (*blocks.METHODS, *(k + "-symmetric" for k in billion.KINDS), "rust-batched",
           "rust-refined")


def batch_rounds(n, group, workers):
    """Equal-cost jobs, with one possibly shorter task placed last in the array."""
    complete, remainder = divmod(n, group)
    full_waves, tail = divmod(complete, workers)
    return full_waves * group + (group if tail else remainder)


def project(years, per_block, *, workers=256, efficiency=.70, capacity=1000, group=1,
            throttle=None, fan=16):
    need(years in blocks.SIZES, "unsupported design")
    if throttle is None:
        throttle = workers
    for v in (workers, capacity, group, throttle, fan):
        need(type(v) is int and v > 0, "positive integer dimensions required")
    need(2 <= fan <= 64, "invalid fanout")
    need(math.isfinite(per_block) and per_block > 0, "need positive CPU seconds per block")
    need(0 < efficiency <= 1, "efficiency must be in (0,1]")
    count = 400 * years
    shape = Shape(years, count, fan=fan)
    arrays = tasks = rounds = 0
    parallel = min(workers, throttle, capacity)
    for stage, offset, total, size in batches(shape, capacity, group):
        if stage:
            break
        arrays += 1
        tasks += size
        n = min(total-offset, capacity*group)
        rounds += batch_rounds(n, group, parallel)

    cpu = 2*count * per_block / 3600
    wall = rounds * per_block / efficiency / 3600
    need(0 < cpu < math.inf and 0 < wall < math.inf, "time outside numeric range")
    return dict(years_each_way=1000000*years, jobs_both_directions=2*count,
                cpu_seconds_per_block=per_block, cpu_hours=cpu, workers=workers,
                capacity=capacity, group=group, throttle=throttle,
                efficiency=efficiency, arrays=arrays, tasks=tasks,
                serial_block_times=rounds, array_wall_hours=wall,
                ideal_wall_hours=cpu/workers, effective_concurrency=cpu/wall,
                later_stage_slots=shape.jobs[1:])


def estimate(years, method, seconds, **kw):
    need(years in blocks.SIZES and method in METHODS, "unsupported design or method")
    if seconds is not None:
        source = "user-supplied CPU seconds per block"
    else:
        if method == "rust-refined":
            need(years == 10000, "refined weights require the ten-billion-year tests")
            sys.path.insert(0, str(HERE.parent / "refined"))
            import benchmark
            data = benchmark.get(benchmark.HERE / "timings.json")
            benchmark.check(data)
            rows = data["refined"][:2]
        elif method == "rust-batched":
            data = symmetric.grouped()
            need(str(years) in data, "no calibration for this horizon, pass --seconds-per-block")
            rows = data[str(years)]["batched"]["leaves"]
        elif method.endswith("-symmetric"):
            if years == billion.DESIGN:
                rows = billion.calibration()[method.removesuffix("-symmetric")]["leaves"]
            else:
                data = symmetric.calibration()
                need(method == "c-symmetric" and str(years) in data,
                     "no calibration for this method and horizon, pass --seconds-per-block")
                rows = data[str(years)]["symmetric"]["leaves"]
        else:
            rows = blocks.calibration()[str(years)][method]["leaves"]
        seconds = statistics.mean(x["cpu"] for x in rows)
        source = f"{method} mean, {len(rows)} complete blocks near the epoch"
    return dict(basis=source, **project(years, seconds, **kw))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--million-years", type=int, required=True, choices=sorted(blocks.SIZES))
    parser.add_argument("--method", choices=METHODS, default="direct")
    parser.add_argument("--seconds-per-block", type=float, help="override the measured mean")
    parser.add_argument("--workers", type=int, default=256, help="available single-core workers")
    parser.add_argument("--efficiency", type=float, default=.70, help="fraction of ideal worker speed")
    parser.add_argument("--capacity", type=int, default=1000, help="array size limit")
    parser.add_argument("--throttle", type=int, help="active tasks per array, defaults to workers")
    parser.add_argument("--group", type=int, default=1, help="jobs per array task")
    parser.add_argument("--fan", type=int, default=16, help="fanout used for later stage counts")
    parser.add_argument("--json", action="store_true")
    args = vars(parser.parse_args())
    raw = args.pop("json")
    years = args.pop("million_years")
    try:
        r = estimate(years, args.pop("method"), args.pop("seconds_per_block"), **args)
    except ValueError as exc:
        parser.error(str(exc))
    r["exclusions"] = "checkpoints, build, queue, I/O, retries, joins and final audit"
    if years == 10000:
        r["scenario"] = "Ten billion years is a scenario. The numerical premise remains open."
    if raw:
        print(json.dumps(r, indent=2))
        return
    if "scenario" in r:
        print(r["scenario"])
    print(f"{r['years_each_way']:,} years each way, {r['jobs_both_directions']:,} proof jobs")
    print(f"{r['basis']}, {r['cpu_seconds_per_block']:.2f} CPU seconds per block")
    print(f"{r['cpu_hours']:,.1f} CPU hours in both directions")
    print(f"{r['arrays']:,} sequential arrays with {r['tasks']:,} tasks in all")
    print(f"{r['array_wall_hours']:,.2f} hours for the block stage at {r['efficiency']:.0%} speed")
    if r["later_stage_slots"] is not None:
        print("Later stages have", r["later_stage_slots"], "slots, excluded from the time estimate.")
    print("Excludes", r["exclusions"]+".")


if __name__ == "__main__":
    main()
