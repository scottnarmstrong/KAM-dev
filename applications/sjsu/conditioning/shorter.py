#!/usr/bin/env python3
"""Make the plan of a shorter duration from the first blocks of a longer proof plan.

The theorem of a block names its two end states and its dates, not the duration of the run.
So the blocks of the first hundred million years of a billion-year plan can also be joined
into a theorem of their own, with the tolerances of the longer design. This program writes the
plan of the shorter run (native/plan.py) from the first rows of the same tables and copies the
finished blocks into it. The joins and the audit are the usual ones.

  prepare  cut the tables of --plan after --pieces blocks and write the plan --out
  copy     copy the finished blocks of --plan into --out, on --jobs processors

Every block is checked by native/jobs.py before and after the copy: the Lean source must be
the one that the shorter plan asks for, letter for letter, and the files must match their
digests. The new record keeps all fields, names the new plan and adds `copied_from`. Nothing here
enters a proof: the final audit of the shorter plan rechecks every record.
"""
from __future__ import annotations

import argparse
import dataclasses
import os
import shutil
import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

FILES = ("Proof.lean", "proof.olean", "report.log")
old = new = None


def cut(source, target, size):
    with source.open("rb") as src, target.open("xb") as dst:
        while size:
            data = src.read(min(size, 1 << 24))
            if not data:
                raise ValueError("table too short: " + str(source))
            dst.write(data)
            size -= len(data)


def copy(slot):
    """0 if the block has no proof yet, 1 if it was there already, 2 if it was copied."""
    import jobs
    from engine import need, put
    p = new.shape.part(0, slot)
    need(p == old.shape.part(0, slot), "different block")
    dest, src = new.folder(p), old.folder(p)
    if dest.exists():
        jobs.verify(new, p)
        return 1
    if not src.exists():
        return 0
    info = jobs.verify(old, p)
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent, prefix=".copying-") as tmp:
        stage = Path(tmp)/"complete"
        stage.mkdir()
        for name in FILES:
            shutil.copyfile(src/name, stage/name)
        need(jobs.versions(stage) == info["files"], "the block changed during the copy")
        put(stage/"record.json", dict(info, plan=new.key, copied_from=old.key))
        stage.rename(dest)
    jobs.verify(new, p)
    return 2


def main():
    global old, new
    q = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    q.add_argument("action", choices=["prepare", "copy"])
    q.add_argument("--native", type=Path, required=True)
    q.add_argument("--plan", type=Path, required=True, help="the longer plan")
    q.add_argument("--out", type=Path, required=True, help="the shorter plan")
    q.add_argument("--pieces", type=int, help="blocks in each direction")
    q.add_argument("--jobs", type=int, default=os.cpu_count())
    a = q.parse_args()
    sys.path.insert(0, str(a.native.resolve()))
    import plan
    old = plan.Plan(a.plan, audit=a.action == "prepare")
    if a.action == "prepare":
        plan.need(a.pieces and a.pieces < old.shape.count, "--pieces must be below the longer plan")
        a.out.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=a.out.resolve().parent, prefix=".cutting-") as tmp:
            tables = {s: Path(tmp)/(s+".bin") for s in plan.SIDES}
            for s, f in tables.items():
                cut(old.home/(s+".bin"), f, (a.pieces+1)*plan.ROW)
            new = plan.prepare(a.out, old.engine, dataclasses.replace(old.shape, count=a.pieces), tables)
        print(f"{new.home.name}: {a.pieces} blocks in each direction, plan {new.key}")
        return
    new = plan.Plan(a.out)
    plan.need(old.shape == dataclasses.replace(new.shape, count=old.shape.count) and
              old.spec["key"] == new.spec["key"], "different designs or engines")
    total = [0, 0, 0]
    with Pool(a.jobs) as pool:
        for r in pool.imap_unordered(copy, range(new.shape.jobs[0]), chunksize=16):
            total[r] += 1
    print(f"{new.home.name}: {total[2]} blocks copied, {total[1]} already there, {total[0]} without a proof")


if __name__ == "__main__":
    main()
