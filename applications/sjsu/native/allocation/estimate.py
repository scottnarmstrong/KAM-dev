#!/usr/bin/env python3
"""Model block-stage time in one allocation. There is no array-size cap."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "bench"), str(HERE.parent)]
import blocks
import budget


def estimate(length, method, seconds, workers, efficiency, fan):
    count = 800*length
    # A single batch of individual slots has the same number of waves
    # as a stride of one slot per rank on each round.
    d = budget.estimate(length, method, seconds, workers=workers, efficiency=efficiency,
                        capacity=count, throttle=workers, group=1, fan=fan)
    time = d["array_wall_hours"]
    useful = min(count, workers)
    return dict(years_each_way=d["years_each_way"], blocks=count, workers=workers,
                tasks=useful, efficiency=efficiency, waves=d["serial_block_times"],
                basis=d["basis"], seconds_per_block=d["cpu_seconds_per_block"],
                cpu_hours=d["cpu_hours"], wall_hours=time, allocated_core_hours=workers*time,
                remaining_stage_sizes=d["later_stage_slots"],
                exclusions="setup, checkpoint generation, I/O, retries, imbalance, joins and audit")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--million-years", type=int, required=True, choices=sorted(blocks.SIZES))
    p.add_argument("--workers", type=int, required=True)
    p.add_argument("--method", choices=(*blocks.METHODS, "c-symmetric"), default="direct")
    p.add_argument("--seconds-per-block", type=float)
    p.add_argument("--efficiency", type=float, default=.7)
    p.add_argument("--fan", type=int, default=16)
    p.add_argument("--json", action="store_true")
    a = p.parse_args()
    try:
        r = estimate(a.million_years, a.method, a.seconds_per_block, a.workers, a.efficiency, a.fan)
    except ValueError as exc:
        p.error(str(exc))
    if a.json:
        print(json.dumps(r, indent=2))
    else:
        print(f"{r['years_each_way']:,} years each way, {r['blocks']:,} block jobs")
        print(f"{r['basis']}, {r['seconds_per_block']:.2f} CPU seconds per block")
        print(f"{r['tasks']:,} tasks, {r['waves']:,} waves on the busiest ranks")
        print(f"{r['cpu_hours']:,.1f} CPU hours at measured speed, "
              f"{r['wall_hours']:.2f} wall hours at {a.efficiency:.0%} speed")
        print(f"{r['allocated_core_hours']:,.1f} core hours if reserving {a.workers:,} cores")
        print("Later stages have", r["remaining_stage_sizes"], "jobs or reused results.")
        print("Excludes", r["exclusions"]+".")


if __name__ == "__main__":
    main()
