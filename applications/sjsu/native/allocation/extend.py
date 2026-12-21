#!/usr/bin/env python3
"""Reuse unchanged leaf proofs when extending both checkpoint tables, rebuilding every join."""
from __future__ import annotations

import argparse
from dataclasses import replace
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import jobs
from engine import need, put, sha
from plan import Plan, ROW, SIDES


def dimensions(left, right):
    """Only the number of pieces may increase, at the same design duration."""
    need(left.count < right.count and replace(left, count=right.count) == right,
         "keep all proof settings and increase the piece count")
    need(left.length != 1 and not left.reserve, "use the ordinary long plans with supplied tables")


def compatible(source, target):
    dimensions(source.shape, target.shape)
    need(not source.home.is_relative_to(target.home) and not target.home.is_relative_to(source.home),
         "choose disjoint plans")
    for key in ("driver", "engine", "key", "project", "version"):
        need(source.spec[key] == target.spec[key], "different plan setting " + key)
    # Include the terminal checkpoint of the last piece in each direction.
    names = {side+ext: size for side in SIDES for ext, size in ((".bin", ROW), (".idx", 32))}
    for plan in source, target:
        need(set(names) == set(plan.spec["inputs"]), "missing table or row hashes")
    for name, size in names.items():
        before, after = source.home/name, target.home/name
        expected = size*(source.shape.count+1)
        need(before.stat().st_size == expected and
             after.stat().st_size == size*(target.shape.count+1), "wrong length " + name)
        with before.open("rb") as a, after.open("rb") as b:
            while expected:
                n = min(expected, 1 << 20)
                block = a.read(n)
                need(len(block) == n and b.read(n) == block, "different prefix " + name)
                expected -= n


def leaf(source, target, slot, copy):
    part = source.shape.part(0, slot)
    need(part == target.shape.part(0, slot) and part.leaf, "different piece")
    old, new = source.folder(part), target.folder(part)
    old_hash = sha(old/"record.json")
    data = jobs.verify(source, part)
    need(data.get("carried_from") is None, "reserve conversion cannot be extended")
    method = data["method"]
    need(source.proof(part, method) == target.proof(part, method), "different proof statement")
    receipt = dict(data, plan=target.key, reused_prefix=dict(plan=source.key, record=old_hash))
    fresh = copy and not new.exists()
    if fresh:
        new.parent.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(dir=new.parent, prefix=".prefix-") as tmp:
            stage = Path(tmp)/"complete"
            stage.mkdir()
            for field in ("Proof.lean", "proof.olean", "report.log"):
                shutil.copyfile(old/field, stage/field)
            need(jobs.versions(stage) == data["files"], "source changed during copy")
            need(sha(old/"record.json") == old_hash, "source receipt changed")
            put(stage/"record.json", receipt)
            stage.rename(new)
    need(jobs.verify(target, part) == receipt, "expected this exact prefix copy")
    need(sha(old/"record.json") == old_hash, "source receipt changed")
    return fresh, data["cpu"]


def reuse(source, target, mode, first=0, stop=None):
    """Call with audited plans on a trusted filesystem. Only copy mode writes files."""
    need(mode in ("inspect", "copy", "verify"), "invalid mode")
    compatible(source, target)
    if stop is None:
        stop = source.shape.jobs[0]
    need(0 <= first < stop <= source.shape.jobs[0], "invalid leaf slot range")
    report = dict(source=source.key, target=target.key, first=first, stop=stop,
                  eligible=stop-first, total_leaves=target.shape.jobs[0])
    if mode == "inspect":
        return report
    copied = 0
    cpu = 0.0
    for slot in range(first, stop):
        fresh, seconds = leaf(source, target, slot, mode == "copy")
        copied += fresh
        cpu += seconds
    return dict(report, copied=copied, verified=stop-first, original_cpu_seconds=round(cpu, 4))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["inspect", "copy", "verify"])
    parser.add_argument("--source", type=Path, required=True, help="shorter run")
    parser.add_argument("--out", type=Path, required=True, help="prepared longer plan")
    parser.add_argument("--first", type=int, default=0, help="initial leaf slot inclusive")
    parser.add_argument("--stop", type=int, help="exclusive stop in the shorter plan")
    opt = parser.parse_args()
    short, long = [Plan(f, audit=True) for f in (opt.source, opt.out)]
    result = reuse(short, long, opt.mode, opt.first, opt.stop)
    for plan in (short, long):
        need(Plan(plan.home, audit=True).key == plan.key, "plan changed during operation")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
