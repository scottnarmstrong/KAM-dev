#!/usr/bin/env python3
"""Propose a short pair of first-order tables from external axes or quadratic pins."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "tensor")]
import axes
from axes import need, sha
from compare import propose
import inputs
import plan
import reframe


def start(engine, side, path, pins):
    if pins:
        pin = inputs.Pin.read(path)
        row, digest = reframe.initial(pin, side), pin.digest()
    else:
        values, digest = axes.load(path)
        seed = axes.example(engine, side)
        row = plan.unpack(axes.epoch(seed, side, values))
    need(row[:12] == axes.example(engine, side)[:12], "wrong engine epoch")
    return row, digest


def tables(engine, out, paths, length, quarters, pins=False):
    """Make one interval per direction. The caller still needs to run the Lean checker."""
    need(length in axes.LENGTHS and 0 < quarters <= plan.BLOCK and plan.BLOCK % quarters == 0,
         "quarter count must divide 10000")
    out = out.resolve()
    need(not out.exists() and not out.is_relative_to(engine.kam) and
         not out.is_relative_to(engine.home), "choose a fresh scratch directory")
    design = 1000 if pins else length  # All quadratic jobs use Giga polynomials.
    info = dict(quarters=quarters, years_each_way=quarters/4, engine=engine.key,
                mode="pins" if pins else "axes", inputs={}, tables={})
    if not pins:
        info["million_years"] = length
    rows = {}
    for side in "FB":
        rows[side], info["inputs"][side] = start(engine, side, paths[side], pins)
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        folder = Path(tmp) / "tables"
        folder.mkdir()
        for side, row in rows.items():
            stop, _ = propose(engine, Path(tmp), row, quarters, design)
            f = folder / (side+".bin")
            f.write_bytes(plan.pack(row)+plan.pack(stop))
            info["tables"][side] = sha(f)
        need(all(sha(paths[s]) == info["inputs"][s] for s in "FB"), "changed inputs")
        axes.put(folder / "trial.json", info)
        folder.rename(out)
    return info


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--million-years", type=int, choices=axes.LENGTHS, help="linear axes files")
    mode.add_argument("--pins", action="store_true", help="quadratic .pin files")
    p.add_argument("--forward", type=Path, required=True)
    p.add_argument("--backward", type=Path, required=True)
    p.add_argument("--quarters", type=int, default=100, help="per side, must divide 10000")
    opt = p.parse_args()
    engine = axes.Engine(opt.engine, audit=True)
    paths = dict(F=opt.forward, B=opt.backward)
    result = tables(engine, opt.out, paths, opt.million_years or 1000, opt.quarters, opt.pins)
    print("Proposals only. Run the proof jobs and audit for this duration.", file=sys.stderr)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
