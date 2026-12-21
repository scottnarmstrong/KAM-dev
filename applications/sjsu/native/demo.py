#!/usr/bin/env python3
"""Make a short pair of proposed checkpoint tables for testing the cluster workflow."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compare import propose
from engine import Engine, need
from plan import pack


def example(e, side):
    name = {"F": "forward0", "B": "backward0"}[side]
    src = (e.app / "SJSUFull/Ten/Examples.lean").read_text(encoding="utf-8")
    fields = src.split("def " + name + " : Tick :=")[1].split("⟩")[0]
    values = [int(x) for x in re.findall(r"-?\d+", fields)]
    need(len(values) == 156, "bad example")
    return values


def tables(e, home, length, pieces, unit):
    need(length in (10, 100, 1000, 10000) and pieces > 0 and 1 <= unit <= 10000 and
         10000 % unit == 0 and pieces*unit <= 10000, "demo must fit in a single block")
    files = {}
    home.mkdir(parents=True)
    for side in "FB":
        path = home / (side + ".bin")
        x = example(e, side)
        with tempfile.TemporaryDirectory() as tmp, path.open("xb") as out:
            out.write(pack(x))
            for _ in range(pieces):
                x, _ = propose(e, Path(tmp), x, unit, length)
                out.write(pack(x))
        files[side] = path
    return files


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--million-years", type=int, default=10)
    p.add_argument("--pieces", type=int, default=3)
    p.add_argument("--unit", type=int, default=2)
    a = p.parse_args()
    e = Engine(a.engine, audit=True)
    need(not a.out.resolve().is_relative_to(e.kam), "use a new folder outside KAM-dev")
    print(tables(e, a.out, a.million_years, a.pieces, a.unit))
