#!/usr/bin/env python3
"""Print a Slurm script for correction passes on one completed coarse pilot."""
from __future__ import annotations

import argparse
from pathlib import Path
import shlex
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from shooting import Pass
from tools import HERE, Tools, need


def jobs(tasks, passes, capacity):
    need(tasks >= 1 and capacity >= 1 and passes >= 1,
         "need at least one batch, one correction pass and one array slot")
    for step in range(passes + 1):
        for start in range(0, tasks, capacity):
            yield "job", step, start, min(tasks-start, capacity)
        yield "merge", step, 0, 1
    yield "final", passes, 0, 1


def script(run, passes, capacity, throttle):
    """Use one dependency chain. Each merge reads all the preceding batches."""
    need(throttle > 0 and run.i == 0, "positive concurrency and stage zero required")
    fixed = shlex.join(list(map(str, (HERE/"worker.sh", HERE/"shooting.py",
                                      run.tools.home, run.home, run.key, run.group, int(run.full)))))
    lines = ["#!/bin/bash", "set -euo pipefail", "dependency=()",
             "# Optional arguments to this script are passed to sbatch.",
             f"# Proposal plan {run.key}. The final job checks table completeness."]
    for action, step, offset, n in jobs(run.tasks, passes, capacity):
        lines.extend([
            'id=$(sbatch --parsable "$@" --ntasks=1 --cpus-per-task=1 ' +
            '"${dependency[@]}" ' +
            f'--job-name=sjsu-{action}-{step}-{offset} --array=0-{n-1}%{min(n, throttle)} ' +
            f'{fixed} {action} {step} {offset} {n})',
            'id=${id%%;*}',
            '[[ "$id" =~ ^[0-9]+$ ]] || { echo "unexpected sbatch job id" >&2; exit 1; }',
            'echo "$id"', 'dependency=("--dependency=afterok:$id")',
        ])
    return "\n".join(lines)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tools", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True, help="directory created by coarse.py")
    p.add_argument("--group", type=int, default=8, help="pieces per batch, fixed across passes")
    p.add_argument("--full-degree", action="store_true")
    p.add_argument("--passes", type=int, default=3, help="corrections after the derivative pass")
    p.add_argument("--capacity", type=int, default=1000, help="site limit on array size")
    p.add_argument("--throttle", type=int, default=256, help="maximum concurrent tasks")
    a = p.parse_args()
    run = Pass(a.out, Tools(a.tools), 0, a.group, a.full_degree)
    run.verify_inputs()
    print(script(run, a.passes, a.capacity, a.throttle))
