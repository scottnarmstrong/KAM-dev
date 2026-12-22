#!/usr/bin/env python3
"""Check all 800 historical decision types, their block proofs and the public input tables."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parent
APP = DRIVER.parent / "validated"
SCHEDULE = APP / "SJSUFull" / "Schedule"
SOURCE = Path("SJSUNative/InspectDecisions.lean")
SUMMARY = b"Matched 800 decision types, block proofs, both input tables and test 400 = true."
END = b"Numerical decisions have not been recomputed."


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path):
    """Check both fingerprints before using the exact bytes that passed."""
    first = json.loads((HERE / "record.json").read_bytes())["million"]["parts"][0]
    require(first["final_claim"] == "SJSUNative.Through1000000.completed", "wrong segment")
    require(path.stat().st_size == first["compressed_bytes"], "wrong size")
    compressed = path.read_bytes()
    require(hashlib.sha256(compressed).hexdigest() == first["compressed_sha256"],
            "different compressed segment")
    raw = gzip.decompress(compressed)
    require(hashlib.sha256(raw).hexdigest() == first["prefix_sha256"], "different export")
    require(len(raw) == first["prefix_bytes"] and raw.count(b"\n") == first["prefix_lines"],
            "wrong export size")
    return raw


def clean():
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    return env


def toolchain():
    env = clean()
    lean = Path(subprocess.check_output(
        ["elan", "which", "lean"], env=env, cwd=APP, text=True).strip())
    version = subprocess.check_output([lean, "--version"], env=env, cwd=APP, text=True)
    require("version 4.35.0," in version, version)
    return lean.parent


def build(work, tools):
    binary = work / "inspect"
    obj = work / "inspect.c"
    for cmd in ([tools / "lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                 "-c", obj, SOURCE],
                [tools / "leanc", "-O1", "-o", binary, obj, "-lLeanExport"]):
        subprocess.run(cmd, check=True, cwd=DRIVER, env=clean())
    return binary


def command(tools, binary, project, schedule=SCHEDULE):
    cmd = [binary, schedule]
    if project:
        module = APP / ".lake/build/lib/lean/SJSUFull/Schedule/Confinement.olean"
        require(module.is_file(), f"build the opt-in application first, missing {module}")
        cmd = [tools / "lake", "env", *cmd, "--project"]
    return cmd


def run(tools, binary, raw, project):
    cmd = command(tools, binary, project)
    result = subprocess.run(cmd, input=raw, cwd=APP, env=clean(), capture_output=True)
    require(result.returncode == 0 and not result.stderr,
            (result.stdout + result.stderr)[:2000].decode(errors="replace"))
    lines = result.stdout.splitlines()
    require(lines and lines[0] == SUMMARY and lines[-1] == END, "unexpected inspection output")
    if project:
        names = ["SJSUNative.Through1000000.completed"] + [
            "SJSUDecisionAudit.Result." + n
            for n in ("exactOrbit", "physical", "canonical", "noCrossing")]
        expected = [f"Kernel accepted {n} with the 3 standard axioms and 800 decisions.".encode()
                    for n in names]
        require(lines[2:-1] == expected, "different checked conclusions")
    else:
        require(lines[1:-1] == [b"Compared expressions only. No kernel replay in this pass."],
                "unexpected inspection mode")
    print(result.stdout.decode(), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("segment", type=Path, help="1-decision.ndjson.gz from SJSU-lean-kernel")
    parser.add_argument("--project", action="store_true",
                        help="also replay against the built application and check four conclusions")
    args = parser.parse_args()
    raw = read(args.segment)
    tools = toolchain()
    with tempfile.TemporaryDirectory() as work:
        run(tools, build(Path(work), tools), raw, args.project)


if __name__ == "__main__":
    main()
