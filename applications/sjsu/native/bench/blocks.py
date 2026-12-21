#!/usr/bin/env python3
"""Compare the two Lean calculation paths on a few complete blocks from the epoch."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import jobs
import plan
from engine import Engine, get, need, put, sha

# Counts per direction. Even the longest test covers only 5,000 years each way.
SIZES = {10: 1, 100: 2, 1000: 1, 10000: 1}
METHODS = ("direct", "c")


def table(length, side):
    """Text files have one hex-encoded checkpoint per line."""
    entry = HERE / f"{length}-{side}.hex"
    lines = entry.read_text(encoding="ascii").splitlines()
    need(len(lines) == SIZES[length] + 1, "wrong sample size")
    rows = [bytes.fromhex(line) for line in lines]
    need(all(len(x) == plan.ROW and x.hex() == t for t, x in zip(lines, rows)), "bad sample")
    return b"".join(rows)


def expected(length):
    return {s: hashlib.sha256(table(length, s)).hexdigest() for s in "FB"}


def prepare(home, engine, length, method):
    """Create or reopen the exact test, including the prescribed nonzero endpoint."""
    size = SIZES[length]
    shape = plan.Shape(length, size, method=method)
    out = home / f"{length}-{method}"
    if out.exists():
        p = plan.Plan(out, audit=True)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            files = {}
            for s in "FB":
                files[s] = Path(tmp) / (s + ".bin")
                files[s].write_bytes(table(length, s))
            p = plan.prepare(out, engine, shape, files)
    need(p.shape == shape and p.engine.key == engine.key, "different calibration")
    need({s: sha(out / (s+".bin")) for s in "FB"} == expected(length), "different inputs")
    return p


def check_cost(info, method):
    clock = [info[k] for k in ("cpu", "generator", "lean")]
    need(all(type(v) in (float, int) and 0 <= v < float("inf") for v in clock), "bad timing")
    total, generator, lean = clock
    need(total == generator + lean and lean > 0, "inconsistent CPU times")
    need((method == "direct") == (generator == 0), "generator cost missing or unexpected")


def check(length, record):
    """Consistency checks on recorded figures. Only a fresh run actually calls Lean."""
    size = SIZES[length]
    need(record["steps"] == plan.BLOCK and record["years_each_way"] == size * 2500,
         "wrong number of years")
    need(record["table"] == expected(length), "changed checkpoints")
    shape = plan.Shape(length, size)
    tags = {shape.tag(part) for stage, slot, part in jobs.records(shape)}
    for method in METHODS:
        trial = record[method]
        need(len(trial["leaves"]) == 2*size, "number of jobs")
        for i, leaf in enumerate(trial["leaves"]):
            check_cost(leaf, method)
            part = shape.part(0, i)
            need(leaf["name"] == shape.tag(part), "wrong job")
        need(0 < trial["joins"] < float("inf"), "missing assembly timing")
        need(isinstance(trial["reports"], dict) and set(trial["reports"]) == tags,
             "missing or extra axiom digest")
        for digest in [trial["root"], *trial["reports"].values()]:
            need(isinstance(digest, str) and len(digest) == 64 and
                 all(x in "0123456789abcdef" for x in digest), "invalid report digest")
    need(record["direct"]["reports"] == record["c"]["reports"], "different axiom reports")
    need(record["direct"]["root"] == record["c"]["root"], "different final proof")


def compare(length, plans):
    """Audit the plans, proofs, inputs, conclusion and complete axiom reports."""
    key = None
    statements = {}
    results = dict(steps=plan.BLOCK, years_each_way=2500*SIZES[length], table=expected(length))
    for method in METHODS:
        p = plans[method]
        spec = p.spec
        shape = p.shape
        need(shape == plan.Shape(length, SIZES[length], method=method), "wrong comparison")
        fixed = [spec[k] for k in ("inputs", "key", "project", "driver")]
        if key is not None:
            need(key == fixed, "inconsistent engines, proofs or inputs")
        key = fixed
        need({s: sha(p.home / (s+".bin")) for s in "FB"} == results["table"], "wrong input")
        summary = jobs.status(p.home, audit=True)
        need(summary["compiled_decisions"] == 2*shape.count, "missing assumption")
        leaves, reports, joins = [], {}, 0
        for stage, slot, part in jobs.records(shape):
            info = get(p.folder(part) / "record.json")
            name = info["name"]
            source = (p.folder(part) / "Proof.lean").read_text(encoding="utf-8")
            if not stage:
                source = (source[:source.index("private ")] +
                          source.split("theorem valid : ")[1].split(" :=")[0])
            need(statements.setdefault(name, source) == source, "different statement or join")
            reports[info["name"]] = info["files"]["report.log"]
            if stage:
                joins += info["cpu"]
                continue
            need(info["method"] == method and len(leaves) == slot, "unmatched leaves")
            leaves.append(dict(name=info["name"], cpu=info["cpu"],
                               generator=info["generator"]["cpu"], lean=info["compiler"]["cpu"]))
        root = shape.part(shape.depth+1, 0)
        results[method] = dict(leaves=leaves, reports=reports, joins=joins,
                               root=sha(p.folder(root) / "Proof.lean"))
    check(length, results)
    return results


def calibration(path=HERE / "blocks.json"):
    data = get(path)
    need(set(data) == {str(n) for n in SIZES}, "need all four calibrations")
    for n in SIZES:
        check(n, data[str(n)])
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, help="engine built with --with-c")
    parser.add_argument("--out", type=Path, help="scratch folder outside the checkout")
    parser.add_argument("--run", type=int, choices=sorted(SIZES), help="execute a small paired test")
    opt = parser.parse_args()
    if opt.run is None:
        need(not opt.out and not opt.engine, "choose --run or omit the scratch options")
        calibration()
        print("Matched the tables, reported timings and axiom digests. No Lean calculation ran.")
        return
    need(opt.engine and opt.out, "specify --engine and --out to run a paired test")
    engine = Engine(opt.engine, audit=True)
    home = opt.out.resolve()
    need(not home.is_relative_to(engine.kam) and not home.is_relative_to(engine.home),
         "keep results outside the engine and checkout")
    home.mkdir(exist_ok=True, parents=True)
    plans = {m: prepare(home, engine, opt.run, m) for m in METHODS}
    shape = plans["c"].shape
    for stage, count in enumerate(shape.jobs):
        for slot in range(count):
            order = METHODS if slot % 2 == 0 else METHODS[::-1]
            for m in order:
                print(opt.run, stage, slot, m, flush=True)
                jobs.run(plans[m], stage, slot)
    result = compare(opt.run, plans)
    result["external_generator"] = engine.proposer
    path = home / f"results-{opt.run}.json"
    put(path, result)
    print("Verified both proofs. New timing record in", path)


if __name__ == "__main__":
    main()
