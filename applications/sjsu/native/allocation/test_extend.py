#!/usr/bin/env python3
"""Exercise prefix validation and optionally build a half-year proof extended to one year."""
from __future__ import annotations

import argparse
from dataclasses import replace
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extend
import jobs
import demo
from engine import Engine, get, need, put
from plan import Plan, ROW, Shape, copy_rows, pack, prepare


def reject(call):
    try:
        call()
    except (ValueError, FileNotFoundError):
        return
    raise AssertionError("invalid input accepted")


def small(root):
    left = Shape(10, 2, method="c", batched=True)
    right = replace(left, count=3)
    extend.dimensions(left, right)
    reject(lambda: extend.dimensions(left, left))
    reject(lambda: extend.dimensions(right, left))
    for other in (replace(right, length=100), replace(right, method="direct"),
                  replace(right, unit=2), replace(right, batched=False), replace(right, fan=2)):
        reject(lambda: extend.dimensions(left, other))
    reject(lambda: extend.dimensions(Shape(1, 1), Shape(1, 2)))
    reject(lambda: extend.dimensions(Shape(1000, 1, reserve=True), Shape(1000, 2, reserve=True)))

    def fixture(shape, name, mutate=""):
        home = root/name
        home.mkdir()
        spec = dict(driver={}, engine="engine", key="abc", project="test", version=1, inputs={})
        for side in "FB":
            f = home/(side+".input")
            with f.open("wb") as stream:
                for i in range(shape.count+1):
                    change = int(side == mutate and i == left.count)
                    stream.write(pack([i+change]*156))
            spec["inputs"].update(copy_rows(f, home, side, shape.count+1))
        return SimpleNamespace(home=home, spec=spec, shape=shape, key=name)

    a, b = fixture(left, "a"), fixture(right, "b")
    need(extend.reuse(a, b, "inspect")["eligible"] == 4, "wrong slot count")
    for slot in (-1, 0, 5):
        reject(lambda: extend.reuse(a, b, "inspect", 0, slot))
    for side in "FB":
        c = fixture(right, "bad"+side, side)
        reject(lambda: extend.reuse(a, c, "copy"))
        need(not (c.home/"proofs").exists(), "partial write")
    for key in ("driver", "engine", "key", "project", "version"):
        old = b.spec[key]
        b.spec[key] = "different"
        reject(lambda: extend.compatible(a, b))
        b.spec[key] = old
    f = b.home/"B.idx"
    f.write_bytes(f.read_bytes()[:-1])
    reject(lambda: extend.compatible(a, b))
    print("PASS shape, project, two prefix boundaries, truncation and slot checks", flush=True)


def exercise(root, e):
    longer = Shape(10, 2, unit=2, method="c", batched=True)
    shorter = replace(longer, count=1)
    tables = demo.tables(e, root/"tables", 10, 2, 2)
    cut = {side: root/("first-"+side) for side in "FB"}
    for side in cut:
        cut[side].write_bytes(tables[side].read_bytes()[:2*ROW])
    short = prepare(root/"short", e, shorter, cut)
    long = prepare(root/"long", e, longer, tables)
    reject(lambda: extend.reuse(short, long, "copy"))
    for level, slot, _ in jobs.records(shorter):
        jobs.run(short, level, slot)
    a = jobs.status(short.home, audit=True, regenerate=True)
    need(a["compiled_decisions"] == 2 and a["years_each_way"] == 0.5, "short run")
    old = short.folder(shorter.part(0, 1))
    for name in ("proof.olean", "Proof.lean", "report.log"):
        file = old/name
        data = file.read_bytes()
        file.write_bytes(data+b"x")
        reject(lambda: extend.reuse(short, long, "copy", 1, 2))
        file.write_bytes(data)
    need(extend.reuse(short, long, "copy", 1, 2)["copied"] == 1, "partial copy")
    reject(lambda: extend.reuse(short, long, "verify"))
    need(extend.reuse(short, long, "copy")["copied"] == 1, "continuation")
    need(extend.reuse(short, long, "copy")["copied"] == 0, "retry")
    need(extend.reuse(short, long, "verify")["verified"] == 2, "prefix")
    q = long.folder(longer.part(0, 0))/"record.json"
    rec = get(q)
    put(q, dict(rec, reused_prefix={}))
    reject(lambda: extend.reuse(short, long, "verify"))
    put(q, rec)
    need(jobs.status(long.home)["present"] == 2, "unexpected copied joins")
    reject(lambda: jobs.status(long.home, audit=True))
    for level, slot, _ in jobs.records(longer):
        if level or slot >= 2:
            jobs.run(long, level, slot)
    b = jobs.status(long.home, audit=True, regenerate=True)
    need(b["compiled_decisions"] == 4 and b["years_each_way"] == 1, "extended run")
    need(extend.reuse(Plan(short.home, audit=True), Plan(long.home, audit=True),
                      "verify")["verified"] == 2, "final provenance")
    print("PASS half year to one year each way, audited regenerated proposals", b)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, help="engine with C proposals, optionally using Rust")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        small(Path(tmp))
        if args.engine:
            exercise(Path(tmp), Engine(args.engine, audit=True))
