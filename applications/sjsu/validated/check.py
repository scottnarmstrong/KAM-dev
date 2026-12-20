#!/usr/bin/env python3
"""Build the opt-in application one module at a time and audit its main declarations."""

from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
IMPORT = re.compile(r"^(?:(?:public|meta) )*import ([\w.]+)", re.M)
ACCEPTED = {"propext", "Classical.choice", "Quot.sound"}


def dependency_order() -> tuple[list[str], list[str]]:
    """Read the actual imports of the root. Do not select any certificate library."""
    core: list[str] = []
    app: list[str] = []
    visiting: set[str] = set()

    def visit(name: str) -> None:
        if name in core or name in app:
            return
        if name in visiting:
            raise ValueError(f"import cycle at {name}")
        visiting.add(name)
        is_core = name.startswith("KAM.")
        directory = PROJECT if is_core else HERE
        path = directory.joinpath(*name.split(".")).with_suffix(".lean")
        for dep in IMPORT.findall(path.read_text(encoding="utf-8")):
            if dep.startswith(("KAM.", "SJSUFull.")):
                visit(dep)
            elif dep.split(".")[0] not in {"Mathlib", "Std"}:
                raise ValueError(f"Unexpected import {dep} in {name}")
        visiting.remove(name)
        (core if is_core else app).append(name)

    visit("SJSUFull")
    return core, app


def run(*args: str, quiet: bool = False) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["nice", "-n", "5", "lake", *args],
        cwd=HERE,
        text=True,
        env={**os.environ, "LEAN_NUM_THREADS": "1"},
        stdout=subprocess.PIPE if quiet else None,
        stderr=subprocess.STDOUT if quiet else None,
    )


def build(modules: list[str], title: str) -> None:
    print(f"{title} ({len(modules)} modules)", flush=True)
    if run("build", "--no-build", *("+" + m for m in modules), quiet=True).returncode == 0:
        print("Up to date.", flush=True)
        return
    for i, name in enumerate(modules, 1):
        print(f"[{i}/{len(modules)}] {name}", flush=True)
        run("build", "+" + name).check_returncode()


def audit() -> None:
    expected = re.findall(r"^#print axioms (\S+)", (HERE / "Audit.lean").read_text(), re.M)
    proc = run("env", "lean", "-j1", "Audit.lean", quiet=True)
    print(proc.stdout, end="")
    proc.check_returncode()
    answers = dict(re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",
        proc.stdout,
    ))
    if not expected or set(expected) != answers.keys():
        raise ValueError(f"Axiom report mismatch: {set(expected) ^ answers.keys()}")
    for name, result in answers.items():
        unexpected = {a.strip() for a in result.split(",") if a.strip()} - ACCEPTED
        if unexpected:
            raise ValueError(f"Unexpected axioms for {name}: {unexpected}")
    print(f"Checked {len(answers)} declarations.")


def main() -> None:
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 -I check.py")
    core, app = dependency_order()
    # Do not silently build the mathematical library on a cache miss.
    cached = run("build", "--no-build", "+Mathlib", quiet=True)
    if cached.returncode:
        print(cached.stdout[-2000:], file=sys.stderr)
        raise SystemExit("Check the dependencies and run 'lake exe cache get' here first.")
    build(core, "Required modules of KAM")
    build(app, "Moving-frame proof")
    run("build", "--no-build", "+SJSUFull").check_returncode()
    audit()


if __name__ == "__main__":
    main()
