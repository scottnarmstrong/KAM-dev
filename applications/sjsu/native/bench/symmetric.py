#!/usr/bin/env python3
"""Compare two Lean tests on identical coefficients and endpoint statements."""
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
GROUPED = ("symmetric", "batched")


def shape(length, kind):
    need(kind in (*KINDS, "batched"), "unknown arithmetic")
    return plan.Shape(length, 1, method="c", symmetric=kind == "symmetric", batched=kind == "batched")


def checkpoints(length, side):
    return blocks.table(length, side)[:2*plan.ROW]


def inputs(length):
    return {s: hashlib.sha256(checkpoints(length, s)).hexdigest() for s in "FB"}


def plans(home, engine, length, kinds=KINDS):
    result = {}
    for kind in kinds:
        spec = shape(length, kind)
        out = home / f"{length}-{kind}"
        if out.exists():
            p = plan.Plan(out, audit=True)
        else:
            with tempfile.TemporaryDirectory() as tmp:
                files = {s: Path(tmp) / s for s in "FB"}
                for s in files:
                    files[s].write_bytes(checkpoints(length, s))
                p = plan.prepare(out, engine, spec, files)
        need(p.shape == spec and p.engine.key == engine.key, "incompatible plan")
        need({s: sha(out / (s+".bin")) for s in "FB"} == inputs(length), "different inputs")
        result[kind] = p
    return result


def compare(length, runs, kinds=KINDS):
    result = dict(settings=length, years_each_way=2500, table=inputs(length))
    fixed, common = None, {}
    for kind in kinds:
        p = runs[kind]
        need(p.shape == shape(length, kind),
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
    if kinds == GROUPED:
        result["proposer"] = runs["batched"].engine.proposer
    check(length, result, kinds)
    return result


def check(length, record, kinds=KINDS):
    need(record["settings"] == length and record["years_each_way"] == 2500, "wrong duration")
    need(record["table"] == inputs(length), "different input")
    if kinds == GROUPED:
        need(record["proposer"] == "c-gmp-rust", "wrong proposal generator")
    ref = record[kinds[0]]
    shape = plan.Shape(length, 1)
    tags = [shape.tag(p) for _, _, p in jobs.records(shape)]
    for kind in kinds:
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


def grouped():
    data = get(HERE / "batched.json")
    need(set(data) == set(map(str, blocks.SIZES)), "missing or unknown timing group")
    for n, record in data.items():
        check(int(n), record, GROUPED)
    return data


def show(length, record, kinds=KINDS):
    check(length, record, kinds)
    x, y = [statistics.mean(v["cpu"] for v in record[k]["leaves"]) for k in kinds]
    generator = "Rust/C" if kinds == GROUPED else "C"
    print(f"{length} million-year settings, first block each way. "
          f"{x:.3f} vs {y:.3f} CPU s/block with {generator} proposals, saving {1-y/x:.2%}.")


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--run", type=int, choices=sorted(blocks.SIZES))
    p.add_argument("--batched", action="store_true", help="compare symmetric with grouped, using Rust/C")
    a = p.parse_args()
    kinds = GROUPED if a.batched else KINDS
    if a.run is None:
        need(a.engine is None and a.out is None, "pass --run for new jobs")
        data = grouped() if a.batched else calibration()
        for length, record in data.items():
            show(int(length), record, kinds)
        return
    need(a.engine and a.out, "supply both --engine and --out")
    engine = Engine(a.engine, audit=True)
    need(engine.data["with_rust"] == a.batched, "choose Rust/C for --batched and C/GMP otherwise")
    runs = plans(a.out, engine, a.run, kinds)
    for slot in (0, 1):
        for kind in kinds[::1 if slot == 0 else -1]:
            print("Checking", kind, "FB"[slot], flush=True)
            jobs.run(runs[kind], 0, slot)
    for kind in kinds:
        jobs.run(runs[kind], 1, 0)
    result = compare(a.run, runs, kinds)
    put(a.out / f"{kinds[-1]}-{a.run}.json", result)
    show(a.run, result, kinds)


if __name__ == "__main__":
    cli()
