#!/usr/bin/env python3
"""Offline partition and restart tests. Optionally check 1.5 years with a local Slurm stub."""
from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run
import estimate
import demo
from engine import Engine, need, sha
from plan import Shape, prepare


def rejected(f):
    try:
        f()
    except ValueError:
        return
    raise AssertionError("unexpected pass")


def offline():
    for length in (1, 10, 100, 1000, 10000):
        shape = Shape(length, 400*length)
        for workers in (1, 97, 4096, 16384):
            schedule = list(run.steps(shape, workers))
            need(len(schedule) == len(shape.jobs), "missing stage")
            for item, size in zip(schedule, shape.jobs):
                n = item.tasks
                need((item.start, item.stop, n) == (0, size, min(size, workers)), "wrong bounds")
                # Residue classes are disjoint, and the sum of their lengths is the whole step.
                total = 0
                for rank in range(n):
                    slots = item.slots(rank)
                    need(slots[0] == rank and slots.step == n and slots[-1] < size, "bad stride")
                    total += len(slots)
                need(total == size, "missing or duplicated jobs")
            if length > 1:
                d = estimate.estimate(length, "c", 219, workers, .76, 16)
                need(d["waves"] == (shape.jobs[0]+workers-1)//workers, "wave count")
                need(math.isclose(d["allocated_core_hours"],
                                  219*d["waves"]*workers/(3600*.76)), "allocation cost")
                need(d["remaining_stage_sizes"] == shape.jobs[1:], "assembly sizes")
        # A shell-quoted scratch path is one argument even with spaces and shell syntax.
        p = SimpleNamespace(shape=shape, key="a"*64, home=Path("/demo/it's $HOME;$(false)"))
        script = run.script(p, 4096, per_node=64)
        subprocess.run(["bash", "-n"], input=script, text=True, check=True)
        cmds = [shlex.split(s) for s in script.splitlines() if s.startswith("srun ")]
        need(len(cmds) == len(shape.jobs), "step count")
        for stage, c in enumerate(cmds):
            need(c[c.index("--out")+1] == str(p.home) and p.key in c and sha(run.FILE) in c,
                 "unquoted or unpinned worker")
            n = min(shape.jobs[stage], 4096)
            need(f"--ntasks={n}" in c and f"--nodes={(n+63)//64}" in c, "resource request")
    shape = Shape(10, 19)
    for a, b in ((0, 38), (3, 5), (37, 38), (5, 37)):
        item, = run.steps(shape, 7, first=0, last=0, start=a, stop=b)
        all_slots = sorted(i for k in range(item.tasks) for i in item.slots(k))
        need(all_slots == list(range(a, b)), "partial stage")
    rejected(lambda: list(run.steps(shape, 0)))
    rejected(lambda: list(run.steps(shape, 3, start=1)))
    rejected(lambda: list(run.steps(shape, 3, first=1, last=0)))
    rejected(lambda: list(run.steps(shape, 3, first=0, last=0, stop=39)))
    rejected(lambda: list(run.steps(shape, 3, first=0, last=0, start=2, stop=2)))
    rejected(lambda: run.script(p, 4, per_node=0))
    rejected(lambda: run.rank_number(1, {}))
    rejected(lambda: run.rank_number(1, {"SLURM_PROCID": "1", "SLURM_NTASKS": "1"}))
    env = {"SLURM_PROCID": "2", "SLURM_NTASKS": "13", "SLURM_STEP_NUM_TASKS": "3"}
    need(run.rank_number(3, env) == 2, "step-specific task count")
    rejected(lambda: run.rank_number(13, env))
    with patch.dict(os.environ, env, clear=True), patch.object(run, "Plan", return_value=p):
        step = run.Step(0, 2, 19, 3)
        rejected(lambda: run.run(p.home, step, p.key, "wrong"))
        rejected(lambda: run.run(p.home, step, "wrong", sha(run.FILE)))
        with patch.object(run.jobs, "run") as worker:
            run.run(p.home, step, p.key, sha(run.FILE))
            need([c.args[2] for c in worker.call_args_list] == list(range(4, 19, 3)),
                 "wrong rank jobs")
    print("PASS strides, stage ranges, costs, quoting, resource limits and rejected stale ranks")


# Define srun as a shell function so the test cannot invoke an installed scheduler.
STUB = r"""
srun() {
    local tasks=0
    while [[ "$1" == --* ]]; do
        if [[ "$1" == --ntasks=* ]]; then tasks=${1#*=}; fi
        shift
    done
    (( tasks > 0 && tasks <= 4 )) || return 12
    local rank
    for ((rank=tasks-1; rank>=0; rank--)); do
        SLURM_STEP_NUM_TASKS="$tasks" SLURM_PROCID="$rank" "$@" || return 13
    done
}
"""


def small(engine, home):
    shape = Shape(100, 3, unit=2, fan=2, method="alternate", symmetric=True)
    data = demo.tables(engine, home / "input", shape.length, shape.count, shape.unit)
    plan = prepare(home / "test ' $() plan", engine, shape, data)
    env = dict(os.environ, SLURM_JOB_ID="stub")
    cmd = run.script(plan, 4, per_node=2)
    sub = run.script(plan, 3, first=0, last=0, start=1, stop=4)

    def simulate(s, expect=True):
        p = subprocess.run(["bash", "-s"], input=STUB+s+"\n", text=True, capture_output=True, env=env)
        need((p.returncode == 0) == expect, p.stderr[-500:])
        return p.stdout

    simulate(cmd.replace(plan.key, "0"*64), False)
    simulate(sub)
    need(run.jobs.status(plan.home)["present"] == 3, "partial step")
    wire = simulate(cmd)
    rec = json.loads(wire.splitlines()[-1])
    need(rec == run.jobs.status(plan.home, audit=True) and rec["compiled_decisions"] == 6 and
         rec["years_each_way"] == 1.5, "unexpected final proof")
    need(json.loads(simulate(cmd).splitlines()[-1]) == rec, "different restart")
    print("PASS serial Slurm stub, partial restart, mixed Lean proof, repeated audit", rec)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path)
    opt = parser.parse_args()
    offline()
    if opt.engine:
        with tempfile.TemporaryDirectory() as d:
            small(Engine(opt.engine, audit=True), Path(d))
