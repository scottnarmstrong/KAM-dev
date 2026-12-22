#!/usr/bin/env python3
"""Regenerate the data of one proof job and check the restored block with leanchecker."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import capture
import export
from engine import need, sha
from plan import Plan


def replay(home, slot, fresh):
    plan = Plan(home, audit=True)
    part = plan.shape.part(0, slot)
    rec = capture.check(plan, part)
    checker = plan.engine.lean.parent / "leanchecker"
    with tempfile.TemporaryDirectory() as d:
        base = Path(d).resolve()
        name = rec["name"]
        need(export.stage_objects(plan, part, base, copy=True) == 1, "expected one block")
        obj = base.joinpath(*name.split(".")).with_suffix(".olean.private")
        env = export.environment(plan.engine, base)
        cmd = [checker, "-v"] + (["--fresh"] if fresh else []) + [name]
        run = subprocess.run(cmd, env=env, cwd=base, capture_output=True, text=True)
        expected = "replaying " + name + (" with --fresh" if fresh else "") + "\n"
        need(run.returncode == 0 and not run.stderr and run.stdout == expected,
             "kernel replay error " + (run.stderr + run.stdout)[:800])
        need(capture.check(plan, part) == rec and Plan(home).key == plan.key, "job changed")
        return dict(module=name, plan=plan.key, fresh=fresh, message=run.stdout.strip(),
                    private_sha256=sha(obj), checker_sha256=sha(checker), compiled_decisions=1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="existing plan directory")
    parser.add_argument("--id", type=int, required=True, help="block slot in stage zero")
    parser.add_argument("--fresh", action="store_true",
                        help="also replay the imported declarations")
    args = parser.parse_args()
    print(json.dumps(replay(args.out, args.id, args.fresh), sort_keys=True))
