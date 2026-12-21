#!/usr/bin/env python3
"""Small, offline checks. The optional Lean example covers 1.5 years each way."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import demo
import jobs
import render
import sjsu
import slurm
from engine import Engine, need
from plan import Shape, pack, prepare, unpack


def rejected(fn):
    try:
        fn()
    except (ValueError, FileNotFoundError):
        return
    raise AssertionError("an invalid case was accepted")


@contextmanager
def damage(f):
    content = f.read_bytes()
    try:
        f.write_bytes(bytes([content[0] ^ 1]) + content[1:])
        yield
    finally:
        f.write_bytes(content)


def basic():
    sjsu.check_examples()
    v = [-(2**191), 2**191-1] + [0]*10 + [-(2**127), 2**127-1]*72
    need(unpack(pack(v)) == v, "signed little-endian endpoints")
    rejected(lambda: unpack(pack(v)[:-1]))
    rejected(lambda: Shape(1, 401))
    rejected(lambda: Shape(100, 40001))
    rejected(lambda: Shape(10, 4, 3))
    rejected(lambda: Shape(1000, 0))
    rejected(lambda: Shape(10000, 4000001))
    rejected(lambda: Shape(1, 1, method="c"))
    rejected(lambda: Shape(1, 1, symmetric=True))
    rejected(lambda: Shape(10, 1, symmetric=1))
    rejected(lambda: Shape(1, 1, batched=True))
    rejected(lambda: Shape(10, 1, batched=1))
    rejected(lambda: Shape(10, 1, symmetric=True, batched=True))
    for n in (1, 2, 3, 5, 15, 16, 17, 33, 99, 131, 255, 257, 400):
        for fan in (2, 3, 8, 16, 64):
            s = Shape(1, n, fan=fan)
            for level, count in enumerate(s.jobs):
                for i in range(count):
                    p = s.part(level, i)
                    children = s.children(p)
                    if children:
                        js = [v for d in children for v in s.leaves(d)]
                        need(js == s.leaves(p), "gaps, overlaps or incorrect order")
                        need(2 <= len(children) <= s.fan, "bad arity")
            rejected(lambda: s.part(s.depth+1, 1))
    for years, n in [(10, 4000), (100, 40000), (1000, 400000), (10000, 4000000)]:
        s = Shape(years, n)
        need(s.jobs[0] == 2*n and s.jobs[-1] == 1, "production counts")
        for level, count in enumerate(s.jobs[:-1]):
            need(s.part(level, 0).left == 0 and s.part(level, count-1).right == n,
                 "missing boundary")
        for capacity, group in [(1000, 1), (64, 13), (987, 4)]:
            cursor = [0]*len(s.jobs)
            for level, offset, njobs, count in slurm.batches(s, capacity, group):
                need(offset == cursor[level] and njobs == s.jobs[level], "incorrect offset")
                need(1 <= count <= capacity, "oversized job array")
                cursor[level] = min(offset+group*count, njobs)
            need(cursor == s.jobs, "omitted array tasks")
        _, src, names = render.conclusions(years, s.ticks)
        need(("restarts" in names) == (years == 10) and str(s.ticks) in src, "wrong target")
    print("PASS signed words, checked-in templates, range partitions and full dimensions")


def negative_checks(plan):
    p = plan.shape.part(0, 0)
    folder = plan.folder(p)
    for f in ["proof.olean", "Proof.lean", "report.log"]:
        with damage(folder / f):
            rejected(lambda: jobs.verify(plan, p))
    with damage(plan.home / "F.bin"):
        rejected(lambda: jobs.verify(plan, p))
    with damage(plan.home / "F.idx"):
        rejected(lambda: plan.row("F", 0))
    root = plan.shape.part(plan.shape.depth+1, 0)
    log = (plan.folder(root) / "report.log").read_text()
    tag, _, claims = plan.proof(root, "join")
    deps = plan.shape.leaves(root)
    render.check(log, tag, deps, claims)
    rejected(lambda: render.check(log, tag, deps + deps[:1], claims))
    rejected(lambda: render.check(log, tag, deps[:-1], claims))
    rejected(lambda: render.check(log.replace("Quot.sound", "newAssumption"), tag, deps, claims))
    rejected(lambda: render.check(log.replace("propext", "propext, extra"), tag, deps, claims))
    print("PASS rejected damaged code, proof, log, inputs, duplicate and unexpected assumptions")


def small(e, length, *, symmetric=False, batched=False):
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        spec = Shape(length, 3, unit=2, fan=2, method="alternate", symmetric=symmetric, batched=batched)
        paths = demo.tables(e, base / "input", spec.length, spec.count, spec.unit)
        rejected(lambda: prepare(base / "short", e, Shape(length, 4), paths))
        rejected(lambda: prepare(base / "excess", e, Shape(length, 2), paths))
        home = base / "run"
        plan = prepare(home, e, spec, paths)
        rejected(lambda: jobs.run(plan, spec.depth+1, 0))
        rejected(lambda: jobs.status(home, audit=True))
        for level, count in enumerate(spec.jobs):
            for slot in reversed(range(count)):
                rec = jobs.run(plan, level, slot)
                need(rec == jobs.run(plan, level, slot), "retry changed an existing proof")
        negative_checks(plan)
        result = jobs.status(home, audit=True, regenerate=True)
        need(result["methods"] == {"direct": 3, "c": 3, "join": 5}, "method counts")
        need(result["years_each_way"] == 1.5, "unexpected duration")
        print("PASS mixed Lean proof, repeated jobs, regeneration and final audit", result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path)
    parser.add_argument("--million-years", type=int, choices=sorted(render.SETTINGS), default=10,
                        help="settings for the optional 1.5-year proof")
    parser.add_argument("--symmetric", action="store_true", help="use the equivalent interval formulas")
    parser.add_argument("--batched", action="store_true", help="group signed coefficients")
    opt = parser.parse_args()
    basic()
    if opt.engine:
        small(Engine(opt.engine, audit=True), opt.million_years,
              symmetric=opt.symmetric, batched=opt.batched)
