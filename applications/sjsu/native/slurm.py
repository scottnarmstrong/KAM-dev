#!/usr/bin/env python3
"""Print an inspectable Slurm submission script for an existing SJSU plan. Never submit it."""
from __future__ import annotations

import argparse
from pathlib import Path
import shlex
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from engine import HERE, need
from plan import Plan


def batches(shape, capacity, group):
    need(capacity > 0 and group > 0, "positive array capacity and grouping required")
    for stage, jobs in enumerate(shape.jobs):
        for offset in range(0, jobs, group*capacity):
            count = min(capacity, (jobs-offset+group-1)//group)
            yield stage, offset, jobs, count


def script(plan, capacity, group, throttle):
    """Use one afterok chain, limiting concurrency across stages and subarrays."""
    need(throttle > 0, "positive concurrency required")
    cmd = " ".join(shlex.quote(str(p)) for p in (HERE/"worker.sh", HERE/"sjsu.py", plan.home))
    lines = ["#!/bin/bash", "set -euo pipefail", "dependency=()",
             "# Optional arguments to this script are passed to sbatch.",
             f"# Plan {plan.key}. The final job also audits the whole proof tree."]
    for stage, offset, jobs, count in batches(plan.shape, capacity, group):
        final = int(stage == plan.shape.depth + 1)
        lines += [
            'id=$(sbatch --parsable "$@" --ntasks=1 --cpus-per-task=1 ' +
            '"${dependency[@]}" ' +
            f'--job-name=sjsu-{stage}-{offset} --array=0-{count-1}%{min(count, throttle)} ' +
            f'{cmd} {plan.key} {stage} {offset} {jobs} {group} {final})',
            'id=${id%%;*}',
            '[[ "$id" =~ ^[0-9]+$ ]] || { echo "unexpected sbatch job id" >&2; exit 1; }',
            'echo "$id"', 'dependency=("--dependency=afterok:$id")',
        ]
    return "\n".join(lines)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--capacity", type=int, default=1000, help="site array size limit")
    p.add_argument("--group", type=int, default=1, help="consecutive jobs per array task")
    p.add_argument("--throttle", type=int, default=256, help="maximum simultaneous tasks")
    a = p.parse_args()
    print(script(Plan(a.out, audit=True), a.capacity, a.group, a.throttle))
