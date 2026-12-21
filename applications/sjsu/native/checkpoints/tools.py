#!/usr/bin/env python3
"""Build standalone proposal programs. Neither binary is linked into Lean."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import proposal
from engine import get, need, put, sha, stamp
from plan import BLOCK, ROW, pack, unpack


def inputs(with_rust):
    files = ["tools.py", "march.c", "pilot.cpp", "step.hpp", "initial.h", "fixed.hpp"]
    files += ["../" + name for name in proposal.sources(with_rust)]
    return {f: sha(HERE/f) for f in files}


def build(dest, with_rust=False):
    dest = dest.resolve()
    need(not dest.is_relative_to(HERE.parent), "build outside the proof library")
    dest.mkdir(parents=True)
    env = lambda name, default="": shlex.split(os.environ.get(name, default))
    cpp = env("CXX", "c++") + ["-std=c++20", "-O3", "-Wall", "-Wextra"]
    cpp += env("PILOT_CXXFLAGS") + ["-ffp-contract=off", "-fwrapv"]
    source = inputs(with_rust)
    commands = proposal.commands(dest, "march", with_rust)
    commands.append(cpp + ["checkpoints/pilot.cpp", "-o", str(dest/"pilot")])
    for cmd in commands:
        subprocess.run(cmd, check=True, cwd=proposal.HERE)
    binaries = {f: sha(dest/f) for f in ("march", "pilot")}
    need(inputs(with_rust) == source, "sources changed")
    put(dest/"tools.json", dict(inputs=source, bins=binaries, commands=commands,
                                with_rust=with_rust))


class Tools:
    def __init__(self, path):
        self.home = path.resolve()
        ref = get(self.home/"tools.json")
        need(type(ref.get("with_rust")) is bool and ref["inputs"] == inputs(ref["with_rust"]),
             "proposal code changed")
        need(ref["bins"] == {n: sha(self.home/n) for n in ("pilot", "march")},
             "changed proposal binary")
        self.key = stamp(ref)
        self.pilot = self.home/"pilot"

    def advance(self, x, steps, length, full=False):
        need(0 < steps <= BLOCK and length in (10, 100, 1000, 10000), "invalid parameters")
        pack(x)
        p = subprocess.run([self.home/"march", str(steps), str(int(length != 10)),
                            str(int(full))], check=True, text=True, capture_output=True,
                           input=" ".join(map(str, x))+"\n")
        y = list(map(int, p.stdout.split()))
        pack(y)
        return y


def signed_seed(x, side):
    need(side in ("F", "B") and len(x) == 156, "bad orientation")
    return [-a if side == "B" and (6 <= j < 12 or j >= 84) else a for j, a in enumerate(x)]


def read_row(file, k):
    file.seek(k*ROW)
    return unpack(file.read(ROW))


def gaps(x, y):
    need(len(x) == len(y) == 156, "bad record size")
    return [max(abs(a-b) for a, b in zip(x[u:v], y[u:v])) for u, v in ((0, 12), (12, 156))]


def limits(length):
    if length == 10000:
        return [2**19, 2**29]
    return [2**50, 2**40] if length == 10 else [2**30, 2**34]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--with-rust", action="store_true",
                   help="use Rust for the variation step of the endpoint proposer")
    a = p.parse_args()
    build(a.out, a.with_rust)
    print("Proposal tools", Tools(a.out).key)
