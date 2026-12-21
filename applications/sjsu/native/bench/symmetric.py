#!/usr/bin/env python3
"""Compare the original and symmetric Lean tests on the same proposed coefficients."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import statistics
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import blocks
from blocks import jobs, plan
from engine import Engine, get, need, put, sha

KINDS = ("original", "symmetric")


def checkpoints(length, side):
    return blocks.table(length, side)[:2*plan.ROW]


def inputs(length):
    return {s: hashlib.sha256(checkpoints(length, s)).hexdigest() for s in "FB"}


def plans(home, engine, length):
    result = {}
    for kind in KINDS:
        shape = plan.Shape(length, 1, method="c", symmetric=kind == "symmetric")
        out = home / f"{length}-{kind}"
        if out.exists():
            p = plan.Plan(out, audit=True)
        else:
            with tempfile.TemporaryDirectory() as tmp:
                files = {s: Path(tmp) / s for s in "FB"}
                for s in files:
                    files[s].write_bytes(checkpoints(length, s))
                p = plan.prepare(out, engine, shape, files)
        need(p.shape == shape and p.engine.key == engine.key, "incompatible plan")
        need({s: sha(out / (s+".bin")) for s in "FB"} == inputs(length), "different inputs")
        result[kind] = p
    return result


def compare(length, runs):
    result = dict(settings=length, years_each_way=2500, table=inputs(length))
    fixed, common = None, {}
    for kind in KINDS:
        p = runs[kind]
        need(p.shape == plan.Shape(length, 1, method="c", symmetric=kind == "symmetric"),
             "different proof design")
        key = [p.spec[k] for k in ("key", "project", "driver", "inputs")]
        need(fixed is None or fixed == key, "incompatible environment")
        fixed = key
        proof = jobs.status(p.home, audit=True)
        need(proof["compiled_decisions"] == 2, "wrong proof size")
        leaves, reports = [], {}
        for stage, slot, part in jobs.records(p.shape):
            directory = p.folder(part)
            info = get(directory / "record.json")
            tag = info["name"]
            reports[tag] = info["files"]["report.log"]
            src = (directory / "Proof.lean").read_text(encoding="utf-8")
            if stage == 0:
                literal = src.split("namespace " + tag + "\n")[1].split("private ")[0]
                claim = src.split("theorem valid : ")[1].split(" :=")[0]
                data = [literal, claim, info["witness"]]
                need(common.setdefault(tag, data) == data, "different claim or proposal")
                need(info["method"] == "c" and info["witness"], "expected the C generator")
                item = dict(name=tag, cpu=info["cpu"], generator=info["generator"]["cpu"],
                            lean=info["compiler"]["cpu"], witness=info["witness"])
                blocks.check_cost(item, "c")
                leaves.append(item)
            else:
                need(common.setdefault(tag, src) == src, "different join")
        result[kind] = dict(leaves=leaves, reports=reports,
                            join_cpu=info["cpu"], root=info["files"]["Proof.lean"])
    check(length, result)
    return result


def check(length, record):
    need(record["settings"] == length and record["years_each_way"] == 2500, "wrong duration")
    need(record["table"] == inputs(length), "different input")
    ref = record["original"]
    shape = plan.Shape(length, 1)
    tags = [shape.tag(p) for _, _, p in jobs.records(shape)]
    for kind in KINDS:
        trial = record[kind]
        need(trial["reports"] == ref["reports"] and set(trial["reports"]) == set(tags),
             "different audit reports")
        need(trial["root"] == ref["root"] and 0 < trial["join_cpu"] < float("inf"), "join")
        need([v["name"] for v in trial["leaves"]] == tags[:2], "different segments")
        for a, b in zip(trial["leaves"], ref["leaves"]):
            blocks.check_cost(a, "c")
            need(a["witness"] == b["witness"], "different proposals")
        for value in [trial["root"], *trial["reports"].values(),
                      *(v["witness"] for v in trial["leaves"])]:
            need(len(value) == 64 and all(t in "0123456789abcdef" for t in value), "digest")


def calibration():
    data = get(HERE / "symmetric.json")
    need(set(data) == {"10", "100"}, "missing or unknown timing group")
    for n, record in data.items():
        check(int(n), record)
    return data


def show(length, record):
    check(length, record)
    x, y = [statistics.mean(v["cpu"] for v in record[k]["leaves"]) for k in KINDS]
    print(f"{length} million-year settings, first block each way. "
          f"{x:.3f} vs {y:.3f} CPU s/block with C proposals, saving {1-y/x:.2%}.")


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--run", type=int, choices=sorted(blocks.SIZES))
    a = p.parse_args()
    if a.run is None:
        need(a.engine is None and a.out is None, "pass --run for new jobs")
        for length, record in calibration().items():
            show(int(length), record)
        return
    need(a.engine and a.out, "supply both --engine and --out")
    engine = Engine(a.engine, audit=True)
    need(not engine.data.get("with_rust", False), "compare the same C/GMP generator")
    runs = plans(a.out, engine, a.run)
    for slot in (0, 1):
        for kind in KINDS[::1 if slot == 0 else -1]:
            print("Checking", kind, "FB"[slot], flush=True)
            jobs.run(runs[kind], 0, slot)
    for kind in KINDS:
        jobs.run(runs[kind], 1, 0)
    result = compare(a.run, runs)
    put(a.out / f"symmetric-{a.run}.json", result)
    show(a.run, result)


if __name__ == "__main__":
    cli()
