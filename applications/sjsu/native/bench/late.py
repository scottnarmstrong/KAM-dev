#!/usr/bin/env python3
"""Compare isolated state samples. No claim that any orbit from the epoch reaches these data."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import statistics
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import billion
import compare
import plan
import render
from engine import Engine, get, need, put, sha

INPUT = HERE / "late-inputs.json"
YEARS = (300000000, 372225000, 381950000, 387000000)
DESIGN = 1000
RUNS = 4
PRODUCERS = ("c", "rust")
PROOFS = ("direct", "assisted")


def inputs():
    cases = get(INPUT)
    need([c["year"] for c in cases] == list(YEARS), "different dates")
    for x in cases:
        need(x["length"] == DESIGN and x["side"] == "F", "different design or direction")
        need(x["year"] % 2500 == 0 and plan.unpack(plan.pack(x["start"])) == x["start"],
             "invalid start")
    return cases


def order(methods, i):
    return methods if i % 2 == 0 else methods[::-1]


def proof(case, target, ticks, kind):
    lo = 4*case["year"]
    method = "c" if kind == "assisted" else "direct"
    return render.leaf(DESIGN, "F", lo, lo+ticks, case["start"], target, method, symmetric=True)


def digest(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def trial(index, case, ticks, c, rust, work):
    engines = {"c": c, "rust": rust}
    proposal = work / "proposal.txt"
    attempts = []
    for j in range(RUNS):
        sequence = order(PRODUCERS, index+j)
        cpus = {}
        for k in sequence:
            out, clock = compare.propose(engines[k], work, case["start"], ticks, DESIGN)
            cpus[k] = clock["cpu"]
            blob = proposal.read_bytes()
            if not j and k == sequence[0]:
                expected, target = blob, out
            need(target == out and expected == blob, "changed endpoint or proposal")
        attempts.append(dict(first=sequence[0], **cpus))
    result = dict(year=case["year"], target=target, size=len(expected), witness=sha(proposal),
                  attempts=attempts, order=list(order(PROOFS, index)), proofs={})
    # The two producers wrote the same bytes. Compile that assisted proof once, and
    # compare with a second proof using Lean to compute the proposed coefficients.
    for k in result["order"]:
        e = c if k == "direct" else rust
        with tempfile.TemporaryDirectory(dir=work) as f:
            p = Path(f)
            if k == "assisted":
                (p / "proposal.txt").write_bytes(expected)
            tag, src = proof(case, target, ticks, k)
            name = p / Path(*tag.split(".")).with_suffix(".lean")
            name.parent.mkdir()
            name.write_text(src, encoding="utf-8")
            log, stamp = e.compile(p, tag, {}, True)
            render.check(log, tag, [tag])
            need(result.setdefault("report", log) == log, "different assumptions")
            result["proofs"][k] = dict(source=sha(name), cpu=stamp["cpu"])
    return result


def time_ok(x):
    return type(x) in (float, int) and 0 < x < float("inf")


def check(d):
    need(d["inputs"] == sha(INPUT) and d["settings"] == DESIGN, "different input")
    billion.digest(d["library"])
    ticks = d["ticks"]
    need(type(ticks) is int and 1 <= ticks <= 1024, "short test bounds")
    need(len(d["rows"]) == len(YEARS), "missing or extra case")
    for i, (case, entry) in enumerate(zip(inputs(), d["rows"], strict=True)):
        need(entry["year"] == case["year"], "different year")
        need(len(entry["attempts"]) == RUNS and 0 < entry["size"] <= 135000*ticks, "sample size")
        billion.digest(entry["witness"])
        need(entry["order"] == list(order(PROOFS, i)), "proof timing order")
        need(set(entry["proofs"]) == set(PROOFS), "missing or extra proof")
        for j, a in enumerate(entry["attempts"]):
            need(a["first"] == order(PRODUCERS, i+j)[0], "generator order")
            need(all(time_ok(a[k]) for k in PRODUCERS), "generator time")
        target = entry["target"]
        need(plan.unpack(plan.pack(target)) == target, "invalid target")
        for k in PROOFS:
            tag, src = proof(case, target, ticks, k)
            render.check(entry["report"], tag, [tag])
            rec = entry["proofs"][k]
            need(digest(src) == rec["source"] and time_ok(rec["cpu"]), "proof inputs or timing")


def summarize(d):
    check(d)
    leaves = d["rows"]
    data = {}
    for k in PRODUCERS:
        data[k] = sum(statistics.mean(a[k] for a in e["attempts"]) for e in leaves)
    for k in PROOFS:
        data[k] = sum(e["proofs"][k]["cpu"] for e in leaves)
    data["saving_generator"] = 1-data["rust"]/data["c"]
    data["saving_matched"] = (data["c"]-data["rust"])/(data["c"]+data["assisted"])
    data["saving_direct"] = 1-(data["rust"]+data["assisted"])/data["direct"]
    return data


def show(d):
    s = summarize(d)
    print(f"Four isolated forward samples of {d['ticks']} quarter-year steps apiece.")
    print(f"Generators, mean per pass over all four samples in CPU s. "
          f"C {s['c']:.4f}, Rust {s['rust']:.4f}, saving {s['saving_generator']:.2%}.")
    print(f"Lean CPU s. Direct {s['direct']:.4f}, shared assisted check {s['assisted']:.4f}. "
          f"Adding the Rust time saves {s['saving_direct']:.2%} vs direct Lean, "
          f"{s['saving_matched']:.2%} vs C.")
    print("The sampled starts have no proof of connection to the epoch or one another.")


def main():
    q = argparse.ArgumentParser(description=__doc__)
    q.add_argument("--out", type=Path)
    q.add_argument("--c-engine", type=Path)
    q.add_argument("--rust-engine", type=Path)
    q.add_argument("--steps", type=int)
    args = q.parse_args()
    if all(v is None for v in vars(args).values()):
        return show(get(HERE / "late.json"))
    need(args.out and args.c_engine and args.rust_engine, "provide both engines and new output")
    ticks = 256 if args.steps is None else args.steps
    need(1 <= ticks <= 1024, "short samples only")
    c, rust = Engine(args.c_engine, audit=True), Engine(args.rust_engine, audit=True)
    billion.check_engines(c, rust)
    need(not args.out.exists() and not any(args.out.resolve().is_relative_to(p)
         for p in (c.kam, c.home, rust.home)), "use a fresh output in scratch space")
    data = dict(settings=DESIGN, ticks=ticks, inputs=sha(INPUT), library=sha(c.lib), rows=[])
    for i, case in enumerate(inputs()):
        print("Checking forward sample", case["year"], flush=True)
        with tempfile.TemporaryDirectory() as work:
            data["rows"].append(trial(i, case, ticks, c, rust, Path(work)))
    show(data)
    put(args.out, data)


if __name__ == "__main__":
    main()
