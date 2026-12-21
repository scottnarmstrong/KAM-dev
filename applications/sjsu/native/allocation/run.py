#!/usr/bin/env python3
"""Print a proof script for an existing Slurm allocation, or run one assigned rank."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shlex
import sys

FILE = Path(__file__).resolve()
sys.path.insert(0, str(FILE.parents[1]))
import jobs
from engine import need, sha
from plan import Plan


@dataclass(frozen=True)
class Step:
    stage: int
    start: int
    stop: int
    tasks: int

    def check(self, shape):
        need(0 <= self.stage < len(shape.jobs), "stage outside proof tree")
        need(0 <= self.start < self.stop <= shape.jobs[self.stage], "invalid half-open job range")
        need(1 <= self.tasks <= self.stop-self.start, "invalid number of tasks")

    def slots(self, rank):
        need(0 <= rank < self.tasks, "wrong task rank")
        return range(self.start+rank, self.stop, self.tasks)


def steps(shape, workers, *, first=0, last=None, start=None, stop=None):
    """Emit one step per level. Partial ranges are possible within a single level."""
    need(workers > 0, "positive number of workers required")
    if last is None:
        last = len(shape.jobs)-1
    need(0 <= first <= last < len(shape.jobs), "bad stage selection")
    need(first == last or (start is None and stop is None), "select one stage for a partial range")
    for level in range(first, last+1):
        a = 0 if start is None else start
        b = shape.jobs[level] if stop is None else stop
        result = Step(level, a, b, min(workers, b-a))
        result.check(shape)
        yield result


def script(plan, workers, per_node=None, **options):
    need(per_node is None or per_node > 0, "positive task limit per node required")
    code = sha(FILE)
    lines = ["#!/bin/bash", "set -euo pipefail", "export LEAN_NUM_THREADS=1",
             ': "${SLURM_JOB_ID:?run this script inside an existing Slurm allocation}"',
             f"# Plan {plan.key}. Each step must finish before the next level can start."]
    for item in steps(plan.shape, workers, **options):
        command = ["srun", f"--ntasks={item.tasks}", "--cpus-per-task=1",
                   "--kill-on-bad-exit=0", "--wait=0"]
        if per_node is not None:
            limit = min(per_node, item.tasks)
            command += [f"--nodes={(item.tasks+limit-1)//limit}", f"--ntasks-per-node={limit}"]
        command += ["python3", "-I", str(FILE), "rank", "--out", str(plan.home),
                    "--key", plan.key, "--source", code, "--stage", str(item.stage),
                    "--start", str(item.start), "--stop", str(item.stop), "--tasks", str(item.tasks)]
        lines.append(shlex.join(command))
    return "\n".join(lines)


def rank_number(tasks, env):
    n = env.get("SLURM_STEP_NUM_TASKS", env.get("SLURM_NTASKS", ""))
    rank = env.get("SLURM_PROCID", "")
    need(n.isdigit() and int(n) == tasks, "Slurm task count differs from the step")
    need(rank.isdigit() and 0 <= int(rank) < tasks, "invalid Slurm rank")
    return int(rank)


def run(home, step, key, source):
    need(sha(FILE) == source, "launcher changed")
    rank = rank_number(step.tasks, os.environ)
    plan = Plan(home)
    need(plan.key == key, "different plan")
    step.check(plan.shape)
    slots = step.slots(rank)
    for slot in slots:
        try:
            jobs.run(plan, step.stage, slot)
        except Exception:
            print(f"Failed stage {step.stage}, task rank {rank}, job {slot}.", file=sys.stderr)
            raise
    need(sha(FILE) == source and Plan(home).key == key, "changed launcher or plan")
    if step.stage == len(plan.shape.jobs)-1:
        need(rank == 0 and len(slots) == 1, "invalid final step")
        print(json.dumps(jobs.status(home, audit=True), sort_keys=True))
    elif rank == 0:
        print(f"Stage {step.stage}, rank zero finished {len(slots)} jobs.", flush=True)


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    for mode in ("script", "rank"):
        q = sub.add_parser(mode)
        q.add_argument("--out", type=Path, required=True, help="directory of a prepared proof plan")
        q.add_argument("--start", type=int, required=mode == "rank", help="first slot, inclusive")
        q.add_argument("--stop", type=int, required=mode == "rank", help="end slot, exclusive")
        if mode == "script":
            q.add_argument("--workers", type=int, required=True)
            q.add_argument("--per-node", type=int, help="set a task limit for identical nodes")
            q.add_argument("--first", type=int, default=0, help="first stage, inclusive")
            q.add_argument("--last", type=int, help="last stage, inclusive")
        else:
            q.add_argument("--stage", type=int, required=True)
            q.add_argument("--tasks", type=int, required=True)
            q.add_argument("--key", required=True)
            q.add_argument("--source", required=True)
    a = p.parse_args()
    if a.action == "script":
        plan = Plan(a.out, audit=True)
        print(script(plan, a.workers, a.per_node, first=a.first, last=a.last,
                     start=a.start, stop=a.stop))
    else:
        run(a.out, Step(a.stage, a.start, a.stop, a.tasks), a.key, a.source)


if __name__ == "__main__":
    cli()
