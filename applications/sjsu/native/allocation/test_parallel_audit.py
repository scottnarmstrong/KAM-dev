#!/usr/bin/env python3
"""Check all cut shapes, then optionally build and audit a short proof via a local Slurm stub."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import parallel_audit as audit
from allocation.test import STUB
from engine import Engine, need
from plan import Shape, prepare
import demo
import jobs


def reject(fn):
    try:
        fn()
    except (ValueError, FileNotFoundError, FileExistsError):
        return
    raise AssertionError("invalid input accepted")


def check_shape(s):
    """Compare the exact job enumeration with the cut and each promoted last group."""
    expected = {p for _, _, p in jobs.records(s)}
    need(len(expected) == 1+2*audit.records(s.count, s.fan), "structural count")
    for level in range(s.depth+1):
        pool = s.jobs[level]
        cut, tasks = audit.partition(s, pool)
        need(cut == level and tasks == pool, "wrong partition")
        covered = set()

        def walk(p, top=False):
            if top and p.side and p.level <= level:
                slot = 2*(p.left//s.fan**level)+"FB".index(p.side)
                need(s.part(level, slot) == p, "bad cut identification")
                return
            need(p not in covered, "duplicate")
            covered.add(p)
            for child in s.children(p):
                walk(child, top)

        for i in range(pool):
            start = len(covered)
            p = s.part(level, i)
            walk(p)
            need(len(covered)-start == audit.records(p.right-p.left, s.fan), "bad subtree size")
        walk(s.part(s.depth+1, 0), True)
        need(covered == expected, "different record set")


def layout(s, workers):
    """Report counts without building any trajectory or proof."""
    level, tasks = audit.partition(s, workers)
    loads = [0]*tasks
    for slot in range(s.jobs[level]):
        part = s.part(level, slot)
        loads[slot % tasks] += audit.records(part.right-part.left, s.fan)
    total = 1+2*audit.records(s.count, s.fan)
    return dict(total=total, level=level, roots=s.jobs[level], ranks=tasks,
                busiest=max(loads), upper=total-sum(loads))


def offline():
    for fan in (2, 3, 5, 16, 64):
        for count in (1, 2, 3, 5, 8, 15, 16, 17, 26, 27, 35, 40, 65, 127, 256, 257):
            check_shape(Shape(100, count, fan=fan))
    for duration, n in [(10, 8535), (100, 85337), (1000, 853339), (10000, 8533337)]:
        s = Shape(duration, 400*duration)
        need(1+2*audit.records(s.count, s.fan) == n, "full plan")
        print(duration, "million", layout(s, 256))
        fake = SimpleNamespace(shape=s, key="a"*64, home=Path("test ' $()"))
        with tempfile.TemporaryDirectory() as d:
            code = audit.script(fake, Path(d)/"reports ' $()", 4096, 32, "build",
                                audit_workers=256)
            need("--ntasks=4096" in code and "--ntasks=256" in code and
                 code.count("srun ") == s.depth+4, "scheduler steps")
            subprocess.run(["bash", "-n"], input=code, text=True, check=True)
            reject(lambda: audit.script(fake, Path(d)/"wrong", 1, audit_workers=2))
    print("PASS 80 shapes with promotions and four full schedule counts")


def exercise(plan, tmp):
    """Recheck real jobs including altered files and mismatched rank records."""
    workers = 3
    d = tmp/"mutation"
    audit.begin(plan, d, workers, False, False)
    reject(lambda: audit.begin(plan, d, workers, False, False))
    reject(lambda: audit.shard(plan, d, workers, True, 0))
    _, tasks = audit.partition(plan.shape, workers)
    reject(lambda: audit.shard(plan, d, workers, False, tasks))
    first = d/"rank-0.json"
    log = plan.folder(plan.shape.part(0, 0))/"report.log"
    raw = log.read_bytes()
    try:
        log.write_bytes(raw+b"extra\n")
        reject(lambda: audit.shard(plan, d, workers, False, 0))
    finally:
        log.write_bytes(raw)
    need(not first.exists(), "corrupted report accepted")
    for i in range(tasks-1):
        audit.shard(plan, d, workers, False, i)
    reject(lambda: audit.combine(plan, d, workers, False))
    audit.shard(plan, d, workers, False, tasks-1)
    reject(lambda: audit.shard(plan, d, workers, False, 0))
    correct = first.read_bytes()
    try:
        first.write_bytes((d/"rank-1.json").read_bytes())
        reject(lambda: audit.combine(plan, d, workers, False))
        for change in ("header", "missing", "hash", "count"):
            row = json.loads(correct)["payload"]
            if change == "header":
                row["header"] = "0"*64
            elif change == "missing":
                del row["roots"]["0"]
            elif change == "hash":
                row["roots"]["0"] = "0"*64
            else:
                row["stats"]["methods"]["direct"] += 1
            first.unlink()
            audit.publish(first, row)
            reject(lambda: audit.combine(plan, d, workers, False))
        need(not (d/"complete.json").exists(), "partial audit published")
    finally:
        first.write_bytes(correct)
    return audit.combine(plan, d, workers, False)


def proof(engine, home):
    data = demo.tables(engine, home/"tables", 100, 5, 2)
    s = Shape(100, 5, unit=2, fan=2, method="alternate", batched=True)
    plan = prepare(home/"proof ' $()", engine, s, data)
    env = dict(os.environ, SLURM_JOB_ID="stub")

    def simulate(name, mode, regenerate=False):
        dest = home/name
        cmd = audit.script(plan, dest, 4, 2, mode, regenerate, audit_workers=3)
        p = subprocess.run(["bash", "-s"], input=STUB+cmd+"\n", text=True,
                           capture_output=True, env=env)
        need(p.returncode == 0, p.stderr[-1000:])
        current = json.loads(p.stdout.splitlines()[-1])
        need(current == audit.load(dest/"complete.json")["summary"], "wrong published audit")
        return current

    result = simulate("reports ' $()", "build")
    serial = jobs.status(plan.home, audit=True)
    # A different order of addition can change the last displayed CPU decimal.
    a, b = dict(result), dict(serial)
    need(abs(a.pop("cpu_seconds")-b.pop("cpu_seconds")) <= .000100001 and a == b,
         "serial and distributed audit disagree")
    need(result["compiled_decisions"] == 10 and result["present"] == 19 and
         result["years_each_way"] == 2.5, "proof audit mismatch")
    need(simulate("only", "check", True) == result, "independent check")
    need(simulate("reuse", "finish") == result, "final step restart")
    need(exercise(plan, home) == result, "mutation recovery")
    print("PASS local Slurm stub, actual Lean proof, regeneration and corruptions", result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path)
    opt = parser.parse_args()
    offline()
    if opt.engine:
        with tempfile.TemporaryDirectory() as d:
            proof(Engine(opt.engine, audit=True), Path(d))
