#!/usr/bin/env python3
"""Prepare chart proposals and Lean proofs for two supplied checkpoint tables."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shlex
import sys
import tempfile

FILE = Path(__file__).resolve()
sys.path.insert(0, str(FILE.parent))
import cluster
import inputs
from generate import DESIGNS
from runtime import Runtime, need
from allocation.run import Step, steps, rank_number
from compare import propose
import plan


def demo(runtime, home):
    """Propose three short pieces per side, for a test with an unpaired interval."""
    rt = Runtime(runtime, audit=True)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for side in "FB":
            row = inputs.example(side).frame()
            with (folder / side).open("wb") as stream:
                stream.write(plan.pack(row))
                for _ in range(3):
                    row, _ = propose(rt.engine, folder, row, 2, 1000)
                    stream.write(plan.pack(row))
        return cluster.prepare(home, runtime, "1000", folder / "F", folder / "B", 2, 2, 1, 1)


def script(c, workers, per_node=None, **options):
    need(per_node is None or per_node > 0, "positive tasks per node")
    lines = ["#!/bin/bash", "set -euo pipefail", "export LEAN_NUM_THREADS=1",
             ': "${SLURM_JOB_ID:?run inside an existing Slurm allocation}"']
    for task in steps(c.tree, workers, **options):
        cmd = ["srun", f"--ntasks={task.tasks}", "--cpus-per-task=1", "--wait=0",
               "--kill-on-bad-exit=0"]
        if per_node is not None:
            limit = min(per_node, task.tasks)
            cmd += [f"--nodes={(task.tasks+limit-1)//limit}", f"--ntasks-per-node={limit}"]
        cmd += ["python3", "-I", str(FILE), "rank", "--out", str(c.home), "--key", c.key,
                "--stage", str(task.stage), "--start", str(task.start), "--stop", str(task.stop),
                "--tasks", str(task.tasks)]
        lines.append(shlex.join(cmd))
    return "\n".join(lines)


def rank(c, args):
    need(c.key == args.key, "changed cluster plan")
    s = Step(args.stage, args.start, args.stop, args.tasks)
    s.check(c.tree)
    i = rank_number(s.tasks, os.environ)
    for job in s.slots(i):
        try:
            c.job(s.stage, job)
        except Exception:
            print(f"Failed stage {s.stage}, rank {i}, job {job}", file=sys.stderr)
            raise
    need(c.key == cluster.Cluster(c.home).key, "plan or driver changed during run")
    if s.stage == len(c.tree.jobs)-1:
        print(json.dumps(cluster.Cluster(c.home, audit=True).audit(), sort_keys=True))
    elif i == 0:
        print(f"Rank zero finished stage {s.stage}", flush=True)


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_subparsers(dest="action", required=True)
    for mode in ("demo", "prepare", "show", "script", "job", "rank", "audit"):
        cmd = modes.add_parser(mode)
        cmd.add_argument("--out", type=Path, required=True, help="directory for this calculation")
        if mode in ("demo", "prepare"):
            cmd.add_argument("--runtime", type=Path, required=True)
        if mode == "prepare":
            cmd.add_argument("--design", choices=DESIGNS, required=True)
            cmd.add_argument("--forward", type=Path, required=True)
            cmd.add_argument("--backward", type=Path, required=True)
            cmd.add_argument("--forward-pin", type=Path, help="use this initial forward chart")
            cmd.add_argument("--backward-pin", type=Path, help="use this initial backward chart")
            cmd.add_argument("--span", default=10000, type=int, help="quarters per supplied piece")
            cmd.add_argument("--unit", default=500, type=int, help="quarters per native decision")
            cmd.add_argument("--stride", type=int, help="response sampling in quarters, default span")
            cmd.add_argument("--every", default=1, type=int, help="use every kth sample in the fit")
            cmd.add_argument("--terms", default=28, type=int)
            cmd.add_argument("--order", default=13, type=int)
            cmd.add_argument("--retry", action="store_true")
        if mode == "job":
            cmd.add_argument("--id", type=int, required=True)
        if mode in ("rank", "job"):
            cmd.add_argument("--stage", type=int, required=True)
        if mode in ("rank", "script"):
            cmd.add_argument("--start", type=int, required=mode == "rank")
            cmd.add_argument("--stop", type=int, required=mode == "rank")
        if mode == "rank":
            cmd.add_argument("--tasks", type=int, required=True)
            cmd.add_argument("--key", required=True)
        if mode == "script":
            cmd.add_argument("--workers", type=int, required=True)
            cmd.add_argument("--per-node", type=int)
            cmd.add_argument("--first", type=int, default=0)
            cmd.add_argument("--last", type=int)
        if mode == "audit":
            cmd.add_argument("--regenerate", action="store_true")
    a = p.parse_args()
    if a.action == "prepare":
        stride = a.span if a.stride is None else a.stride
        tree = cluster.prepare(a.out, a.runtime, a.design, a.forward, a.backward,
                               a.span, a.unit, stride, a.every, a.terms, a.order, a.retry,
                               forward_pin=a.forward_pin, backward_pin=a.backward_pin)
        result = dict(tree.describe(), initial=cluster.Cluster(a.out).spec["initial"])
    elif a.action == "demo":
        result = demo(a.runtime, a.out).describe()
    else:
        c = cluster.Cluster(a.out, audit=a.action in ("audit", "show", "script"))
        if a.action == "show":
            result = dict(c.tree.describe(), initial=c.spec["initial"])
        if a.action == "job":
            result = c.job(a.stage, a.id)
        if a.action == "script":
            print(script(c, a.workers, a.per_node, first=a.first, last=a.last,
                         start=a.start, stop=a.stop))
            return
        if a.action == "rank":
            rank(c, a)
            return
        if a.action == "audit":
            result = c.audit(a.regenerate)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    cli()
