#!/usr/bin/env python3
"""Run the standard SJSU proof jobs and retain the extra parts needed by leanexport."""
from __future__ import annotations

import argparse
import errno
import json
import os
from pathlib import Path
import shlex
import shutil
import sys
import tempfile

FILE = Path(__file__).resolve()
sys.path[:0] = [str(FILE.parent), str(FILE.parents[1])]
import jobs
import private
from allocation import run as allocation
from allocation.run import Step, rank_number, steps
from engine import get, need, put, sha, stamp
from plan import Plan


def launcher():
    return stamp([sha(p) for p in (FILE, private.__file__, allocation.__file__)])


def term_record(folder, tag):
    return dict(name=tag, record=sha(folder / "record.json"),
                parts={f: sha(folder / f) for f in private.CONTENT})


def check(plan, part):
    """Check the ordinary proof separately. Associate its extra parts with that exact job."""
    record = jobs.verify(plan, part)
    extra = plan.folder(part)
    need((extra / "terms.json").is_file(), "missing proof terms for " + record["name"])
    need(get(extra / "terms.json") == term_record(extra, record["name"]),
         "changed proof terms for " + record["name"])
    private.check(extra, record)
    return record


class KeepParts:
    """Save both files before the ordinary driver removes the temporary Lean directory."""

    def __init__(self, base, place):
        self.base = base
        self.place = place

    def __getattr__(self, attr):
        return getattr(self.base, attr)

    def compile_log(self, cwd, module, arts, native):
        result = self.base.compile_log(cwd, module, arts, native)
        shutil.copyfile(cwd / (module + ".olean.server"), self.place / "proof.olean.server")
        hint = cwd / "proposal.txt"
        private.store(cwd / (module + ".olean.private"), hint if hint.exists() else None,
                      self.place)
        return result


class Staging:
    """Redirect only the current output. All children still have their original names."""

    def __init__(self, base, part, temp):
        self.base = base
        self.part = part
        self.temp = temp
        self.engine = KeepParts(base.engine, temp)

    def __getattr__(self, attr):
        return getattr(self.base, attr)

    def folder(self, p):
        return self.temp / "complete" if p == self.part else self.base.folder(p)


def job(plan, stage, slot):
    part = plan.shape.part(stage, slot)
    dest = plan.folder(part)
    if dest.exists() or part.level < stage:
        return check(plan, part)
    for child in plan.shape.children(part):
        check(plan, child)
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent, prefix=".terms-") as d:
        temp = Path(d)
        staged = Staging(plan, part, temp)
        rec = jobs.run(staged, stage, slot)
        folder = staged.folder(part)
        for name in private.CONTENT:
            (temp / name).rename(folder / name)
        put(folder / "terms.json", term_record(folder, rec["name"]))
        check(staged, part)
        try:
            folder.rename(dest)
        except OSError as e:
            if e.errno not in (errno.ENOTEMPTY, errno.EEXIST):
                raise
    return check(plan, part)


def audit(home, restore=False):
    original = jobs.status(home, audit=True)
    plan = Plan(home)
    need(original["key"] == plan.key, "plan changed")
    size = full = removed = count = 0
    for _, _, p in jobs.records(plan.shape):
        rec = check(plan, p)
        count += 1
        folder = plan.folder(p)
        meta = private.check(folder, rec)
        size += sum((folder / f).stat().st_size for f in (*private.CONTENT, "terms.json"))
        full += meta["bytes"] + (folder / "proof.olean.server").stat().st_size
        removed += meta["removed"]
        if restore:
            with tempfile.TemporaryDirectory() as d:
                private.restore(plan, p, rec, Path(d) / "proof.olean.private")
    need(count == original["present"], "wrong number of term records")
    return dict(original, private_and_server_bytes=full, retained_bytes=size,
                omitted_proposal_bytes=removed, restored=restore)


def script(plan, workers, per_node=None, first=0, last=None):
    need(per_node is None or per_node > 0, "positive tasks per node required")
    digest = launcher()
    lines = ["#!/bin/bash", "set -euo pipefail", "export LEAN_NUM_THREADS=1",
             ': "${SLURM_JOB_ID:?start in a Slurm allocation}"']
    for step in steps(plan.shape, workers, first=first, last=last):
        args = ["srun", f"--ntasks={step.tasks}", "--cpus-per-task=1", "--wait=0",
                "--kill-on-bad-exit=0"]
        if per_node:
            limit = min(step.tasks, per_node)
            args += [f"--nodes={(step.tasks + limit - 1) // limit}", f"--ntasks-per-node={limit}"]
        args += ["python3", "-I", str(FILE), "rank", "--out", str(plan.home),
                 "--stage", str(step.stage), "--tasks", str(step.tasks),
                 "--key", plan.key, "--source", digest]
        lines.append(shlex.join(args))
    return "\n".join(lines)


def rank(plan, args):
    need(plan.key == args.key and launcher() == args.source, "different plan or launcher")
    need(0 <= args.stage < len(plan.shape.jobs), "bad stage")
    step = Step(args.stage, 0, plan.shape.jobs[args.stage], args.tasks)
    step.check(plan.shape)
    i = rank_number(step.tasks, os.environ)
    for slot in step.slots(i):
        job(plan, step.stage, slot)
    need(Plan(plan.home).key == args.key and launcher() == args.source, "inputs changed")
    if step.stage == len(plan.shape.jobs) - 1:
        print(json.dumps(audit(plan.home), sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="action", required=True)
    for action in ("job", "script", "rank", "audit"):
        cmd = modes.add_parser(action)
        cmd.add_argument("--out", type=Path, required=True, help="existing plan directory")
        if action in ("job", "rank"):
            cmd.add_argument("--stage", type=int, required=True)
        if action == "job":
            cmd.add_argument("--id", type=int, required=True)
        elif action == "script":
            cmd.add_argument("--workers", type=int, required=True)
            cmd.add_argument("--per-node", type=int)
            cmd.add_argument("--first", type=int, default=0)
            cmd.add_argument("--last", type=int)
        elif action == "audit":
            cmd.add_argument("--restore", action="store_true", help="restore each object in turn")
        elif action == "rank":
            cmd.add_argument("--tasks", type=int, required=True)
            cmd.add_argument("--key", required=True)
            cmd.add_argument("--source", required=True)
    args = parser.parse_args()
    plan = Plan(args.out, audit=args.action == "script")
    if args.action == "job":
        print(job(plan, args.stage, args.id)["name"])
    elif args.action == "rank":
        rank(plan, args)
    elif args.action == "script":
        print(script(plan, args.workers, args.per_node, args.first, args.last))
    else:
        print(json.dumps(audit(plan.home, args.restore), sort_keys=True))


if __name__ == "__main__":
    main()
