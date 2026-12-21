#!/usr/bin/env python3
"""Check the short inverse-form experiment. Optional --replay requires a C++20 compiler."""
from __future__ import annotations

import argparse
from fractions import Fraction
import math
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import axes
import rebalance
import watch
from axes import HERE, need, sha
from axes_exact import dyadic
from test import rejects

DATA = HERE/"basis"/"watch"
ORIGINAL = HERE/"basis"/"forward.txt"
ADJUSTED = DATA/"direct.txt"
TRAIN = (0, 3697, 3876, 3877, 3987, 3988, 3999)
TEST = (1823, 2535, 3100, 3986, 3989, 3998)


def compare(work, replay=False):
    data = axes.get(DATA/"observed.json")
    reports = data["runs"]
    design = axes.get(HERE/"basis"/"observed.json")["denser"]
    need(design["axes"] == sha(ORIGINAL), "wrong input")
    if replay:
        watch.build(work/"bin")
    paths = []
    for group, basis, indices, target in [
        ("before", ORIGINAL, TRAIN, 24.6803259294),
        ("held_out", ORIGINAL, TEST, 24.9439302578),
        ("after", ADJUSTED, TRAIN, 21.2171011794),
        ("retested", ADJUSTED, TEST, 21.6351682597),
    ]:
        rows = reports[group]
        need(set(rows) == set(map(str, indices)), "missing window")
        for i in indices:
            path = DATA/f"{i}.txt"
            info = rows[str(i)]
            side, _, key, a, b, _, _ = watch.read_gap(path, 25000)
            need(side == info["side"] == "F" and sha(path) == info["gap"] and
                 key == info["snapshots"] == design["snapshots"] and
                 a == info["start"] == i*25000 and b == info["stop"] and
                 sha(basis) == info["axes"] and info["vertices"] == 100001, "interval")
            need(info["mode"] == ("both" if basis == ORIGINAL else "direct"), "wrong method")
            if group == "before":
                paths.append(work/f"fit-{i}.json")
                axes.put(paths[-1], dict(info, build=data["build"]))
            for name in ("B", "C"):
                peak = info["peaks"][name]
                need(4*a <= peak["quarter"] <= 4*b and math.isclose(peak["value"],
                     peak["rational_at_candidate"][name], rel_tol=5.e-9), "candidate")
            if replay:
                fresh = watch.job(work/"bin", basis, path, 25000, info["mode"])
                for name in info["peaks"]:
                    original, new = (r["peaks"][name] for r in (info, fresh))
                    if name in ("B", "C", "G"):
                        need(math.isclose(original["value"], new["value"], rel_tol=2e-6),
                             "different peak value")
                        if original["quarter"] == new["quarter"]:
                            need(original["rational_at_candidate"] == new["rational_at_candidate"],
                                 "changed candidate")
                print("Replayed", group, i, flush=True)
        b, c = [max(v["peaks"][k]["value"] for v in rows.values()) for k in ("B", "C")]
        need(math.isclose(b*c/10**8, target, rel_tol=1.e-10), "product")
        print(group, b, c, b*c/10**8)
    fit, raw = rebalance.rebalance(ORIGINAL, paths, "direct", 960000000, 800247164)
    need(data["proposal"] == fit and ADJUSTED.read_bytes() == raw, "different fit")
    rejects(lambda: rebalance.rebalance(ORIGINAL, paths, "direct", 960000000, through=10**8))
    rejects(lambda: rebalance.rebalance(ORIGINAL, paths+paths[:1], "form", 1))
    rejects(lambda: rebalance.rebalance(ADJUSTED, paths, "direct", 1))
    rejects(lambda: watch.read_gap(DATA/"0.txt", 1))

    # Two different stored matrices give a lower bound for max B times max C.
    seed = axes.example(SimpleNamespace(app=HERE.parents[1]/"validated"), "F")
    change, _ = watch.coefficients(seed, "F", axes.load(ORIGINAL)[0])
    product = Fraction(1, 10**8)
    for index, (tag, group, interval) in enumerate([("B", "held_out", "3986"),
                                                   ("C", "before", "3988")]):
        peak = reports[group][interval]["peaks"][tag]
        line = (DATA/(tag+".txt")).read_bytes()
        candidate = watch.exact_candidate(change, line, peak["quarter"])
        need(candidate == peak["rational_at_candidate"], "changed rational sample")
        _, values = axes.resample.anchor(line, peak["quarter"])
        product *= change.at(*dyadic(values))[index]
    need(product > Fraction(5, 2)*Fraction(999, 100), "sample obstruction")
    print("Combined lower bound on stored data", float(product))

    for name in watch.DIAGNOSTICS:
        print(name, max(v["peaks"][name]["value"] for g in ("before", "held_out")
                        for v in reports[g].values()))
    for mode in ("pilot", "direct", "form"):
        seconds = 0
        for i in [0, 3988, 3999]:
            row = reports["timings"][f"{i}-{mode}"]
            source = reports["before"][str(i)]
            need(row["mode"] == mode and all(row[k] == source[k] for k in
                 ("side", "gap", "axes", "start", "stop", "snapshots", "vertices")), "timing")
            need(row["cpu_seconds"] > 0, "time")
            seconds += row["cpu_seconds"]
        print(mode, "seconds over 75,000 pilot years", seconds)


def small(work):
    build = work/"check"
    watch.build(build)
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    flags = axes.get(build/"build.json")["flags"]
    subprocess.run(compiler+flags+[str(HERE/"pilot.cpp"), "-o", str(work/"pilot")], check=True)
    for side in "FB":
        seed = axes.example(SimpleNamespace(app=HERE.parents[1]/"validated"), side)
        epoch = work/"initial"
        epoch.write_text(axes.coarse.epoch_input(seed, side))
        series = subprocess.check_output([work/"pilot", "1" if side == "F" else "-1",
                                          "0", "2", "1", epoch]).splitlines(True)
        dest = work/"epochs"
        dest.write_bytes(f"SJSU-PILOT 1 {side} 2 1\n".encode()+b"".join(series[1:-1]))
        jobs = []
        for i in range(2):
            path = work/f"{side}-{i}.txt"
            watch.select(dest, i, path)
            run = watch.job(build, ORIGINAL, path, 1, "both")
            need(run["vertices"] == 5 and run["peaks"]["inverse_gap"]["value"] < 1.e-5,
                 "inverse orientation")
            jobs.append(work/f"{side}-{i}.json")
            axes.put(jobs[-1], run)
        rebalance.rebalance(ORIGINAL, jobs, "direct", 960000000, through=2)
        rebalance.rebalance(ORIGINAL, jobs, "form", 960000000, through=2)
        rejects(lambda: rebalance.rebalance(ORIGINAL, jobs[1:], "direct", 960000000, through=2))
        bad = work/"wrong.txt"
        rows = path.read_bytes().splitlines(True)
        cells = rows[-1].split()
        cells[2] = b"0"*32
        bad.write_bytes(b"".join(rows[:-1])+b" ".join(cells)+b"\n")
        rejects(lambda: watch.job(build, ORIGINAL, bad, 1, "both"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="repeat all 26 numerical comparisons")
    parser.add_argument("--small", action="store_true", help="two new years in both directions")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        compare(Path(d), args.replay)
        if args.small:
            small(Path(d))
    print("PASS inverse rows, column scaling and stored pilot data only")


if __name__ == "__main__":
    main()
