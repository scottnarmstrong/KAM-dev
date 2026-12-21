#!/usr/bin/env python3
"""Exercise the proposed weights on a tiny complete proof and reject modified inputs."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "bench"))
import blocks
from blocks import plan, jobs
from compare import propose
from engine import Engine, need
import refined
import render


def rejected(f, why):
    try:
        f()
    except ValueError as exc:
        need(why in str(exc), "unexpected error "+str(exc)[:350])
        return
    raise AssertionError("incorrect input accepted")


def small():
    for length in (1, 10, 100, 1000):
        rejected(lambda: plan.Shape(length, 1, method="c", refined=True), "use --refined")
    for mode in ("direct", "alternate", "auto"):
        rejected(lambda: plan.Shape(10000, 1, method=mode, refined=True), "use --refined")
    rejected(lambda: plan.Shape(10000, 1, method="c", refined=True, batched=True), "use --refined")
    rejected(lambda: plan.Shape(10000, 1, method="c", refined=True, symmetric=True), "use --refined")
    s = plan.Shape(10000, 4000000, method="c", refined=True)
    tag, code, _ = render.conclusions(10000, s.ticks, refined=True)
    need(tag.endswith("At40000000000") and "Region 40000000000 (1/10^34)" in code and
         "SJSUFeed.Refined.region checked" in code, "wrong target")
    print("PASS design limits and conclusion at 40 billion quarters", flush=True)


def proposals(work, base, extra):
    """The endpoints are untouched by the change of weights."""
    files = {}
    for side in "FB":
        tick = blocks.table(10000, side)[:plan.ROW]
        table = bytearray(tick)
        for k in range(2):
            x = plan.unpack(tick)
            a, _ = propose(base, work, x, 1, 10000)
            b, _ = propose(extra, work, x, 1, 10000)
            need(a == b, "proposal changed a boundary")
            tick = plan.pack(b)
            table.extend(tick)
        files[side] = work / (side+".bin")
        files[side].write_bytes(table)
    return files


def corrupt(work, e):
    start = plan.unpack(blocks.table(10000, "F")[:plan.ROW])
    last, _ = propose(e, work, start, 1, 10000)
    tag, code = render.leaf(10000, "F", 0, 1, start, last, "c", refined=True)
    source = jobs.source_file(work, tag)
    source.parent.mkdir()
    source.write_text(code, encoding="utf-8")
    path = work / "proposal.txt"
    raw = path.read_bytes()
    log, _ = e.compile(work, tag, {}, True)
    render.check(log, tag, [tag])
    p = raw[0]-33
    need(p == 79, "wrong refined length")
    # Change a significant digit in either half of the first solar weight.
    for index in (2+30*(6*p+12), 2+30*(12*p+12)+25):
        changed = bytearray(raw)
        changed[index] = 33+((changed[index]-33) ^ 1)
        path.write_bytes(changed)
        rejected(lambda: e.compile(work, tag, {}, True), "is false")
    for value in (raw[:-1], raw+b"!"):
        path.write_bytes(value)
        rejected(lambda: e.compile(work, tag, {}, True), "is false")
    print("PASS rejection of changed weight halves, truncated and surplus input")


def trial(work, base):
    e = refined.attach(base, audit=True)
    need(e.key != base.key and e.emit != base.emit and e.lib != base.lib, "same engine")
    files = proposals(work, base, e)
    shape = plan.Shape(10000, 2, unit=1, fan=2, method="c", refined=True)
    p = plan.prepare(work / "run", base, shape, files)
    need(p.engine.key == e.key and p.engine.emit == e.emit, "proposal selection")
    for stage, count in enumerate(shape.jobs):
        for slot in range(count):
            jobs.run(p, stage, slot)
    result = jobs.status(p.home, audit=True, regenerate=True)
    need(result["compiled_decisions"] == 4 and result["years_each_way"] == .5, "proof size")
    print("PASS two quarters each way and four decisions", flush=True)
    corrupt(work, e)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path)
    opt = parser.parse_args()
    small()
    if opt.engine:
        with tempfile.TemporaryDirectory() as tmp:
            trial(Path(tmp), Engine(opt.engine, audit=True))
