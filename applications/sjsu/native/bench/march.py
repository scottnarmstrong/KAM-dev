#!/usr/bin/env python3
"""Measure the unverified checkpoint producer on short samples and vary the pass count."""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import billion
import late
import plan
import proposal
from engine import environment, get, need, put, sha, stamp, timed

MODES = ("derivative", "frame")
METHODS = ("c", "rust")


def sources():
    files = [*proposal.sources(True), "checkpoints/march.c", "bench/late-inputs.json"]
    return {f: sha(HERE.parent / f) for f in files}


def start(case, mode):
    x = case["start"].copy()
    if mode == "derivative":
        # The first shooting pass uses a scaled identity in all twelve directions.
        x[12:] = [int(i == j) << 82 for i in range(12) for j in range(12)]
    return x


def trial(path, x, n):
    raw = (" ".join(map(str, x)) + "\n").encode()
    p, clock = timed([path / "march", str(n), "1", "0"], cwd=path, env=environment(),
                     input=raw, capture_output=True, timeout=60, check=True)
    y = list(map(int, p.stdout.split()))
    need(p.stderr == b"" and plan.unpack(plan.pack(y)) == y, "bad output")
    return y, clock["cpu"]


def run(home, measurements):
    late.check(measurements)
    n = measurements["ticks"]
    src = sources()
    for k in METHODS:
        dest = home / k
        dest.mkdir()
        for cmd in proposal.commands(dest, "march", k == "rust"):
            subprocess.run(cmd, check=True, cwd=HERE.parent)
    rows = []
    for i, x in enumerate(late.inputs()):
        for m, mode in enumerate(MODES):
            initial = start(x, mode)
            attempts = []
            for j in range(late.RUNS):
                order = late.order(METHODS, i+j+m)
                pair = {k: trial(home / k, initial, n) for k in order}
                if j == 0:
                    target = pair["c"][0]
                need(pair["c"][0] == target == pair["rust"][0], "different endpoints")
                if mode == "frame":
                    need(target == measurements["rows"][i]["target"], "different proof target")
                attempts.append(dict(first=order[0], **{k: pair[k][1] for k in METHODS}))
            rows.append(dict(mode=mode, year=x["year"], initial=stamp(initial),
                             target=stamp(target), attempts=attempts))
    need(src == sources(), "changed source")
    return dict(ticks=n, sources=src, rows=rows)


def check(record, measurements):
    late.check(measurements)
    need(record["sources"] == sources(), "changed producer or inputs")
    need(record["ticks"] == measurements["ticks"], "different sample length")
    need(len(record["rows"]) == len(late.YEARS)*len(MODES), "wrong number of trials")
    for pos, entry in enumerate(record["rows"]):
        i, m = divmod(pos, len(MODES))
        mode = MODES[m]
        need(entry["mode"] == mode and entry["year"] == late.YEARS[i], "different sample")
        need(entry["initial"] == stamp(start(late.inputs()[i], mode)), "different basis")
        billion.digest(entry["target"])
        if mode == "frame":
            need(entry["target"] == stamp(measurements["rows"][i]["target"]), "wrong target")
        need(len(entry["attempts"]) == late.RUNS, "wrong repetitions")
        for j, a in enumerate(entry["attempts"]):
            need(a["first"] == late.order(METHODS, i+j+m)[0], "wrong order")
            need(all(late.time_ok(a[k]) for k in METHODS), "invalid time")


def scenario(record, local, proof, passes):
    """CPU time for successful leaves and the indicated sweeps. No setup, joins or audit."""
    check(record, local)
    need(type(passes) is int and passes >= 1, "need a positive number of correction passes")
    price = billion.summaries(proof)
    common = (price["c"]["lean"] + price["rust"]["lean"])/2
    count = len(late.YEARS)*late.RUNS*record["ticks"]
    result = {}
    for k in METHODS:
        seconds = {m: sum(a[k] for e in record["rows"] if e["mode"] == m
                          for a in e["attempts"])*plan.BLOCK/count for m in MODES}
        march = seconds["derivative"] + passes*seconds["frame"]
        per = common + price[k]["generator"] + march
        result[k] = dict(**seconds, proposal_hours=march*800000/3600,
                         matched_cpu_hours=per*800000/3600)
    return result


def main():
    q = argparse.ArgumentParser(description=__doc__)
    q.add_argument("--out", type=Path, help="compile both producers and repeat the short tests")
    q.add_argument("--passes", type=int, default=3, help="assumed corrections after the first sweep")
    args = q.parse_args()
    local = get(HERE / "late.json")
    proof = billion.calibration()
    need(args.passes >= 1, "at least one correction")
    if args.out:
        need(not args.out.exists(), "choose fresh output")
        with tempfile.TemporaryDirectory() as tmp:
            d = run(Path(tmp).resolve(), local)
    else:
        d = get(HERE / "march.json")
    s = scenario(d, local, proof, args.passes)
    if args.out:
        put(args.out, d)
    print("Checkpoint scenarios based on four short forward samples.")
    print(f"One derivative sweep, {args.passes} corrections, both time directions.")
    for key in METHODS:
        r = s[key]
        print(f"{key} extrapolated seconds per block, {r['derivative']:.3f} for the derivative, "
              f"{r['frame']:.3f} for each correction. "
              f"{r['proposal_hours']:,.1f} CPU h for all sweeps, "
              f"{r['matched_cpu_hours']:,.1f} with proof blocks at common Lean speed.")
    print("Excludes pilot, fitting, merges, failed attempts, overheads, proof joins and final audit.")
    print("The number of corrections and their convergence are unknown.")


if __name__ == "__main__":
    main()
