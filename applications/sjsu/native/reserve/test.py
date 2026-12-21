#!/usr/bin/env python3
"""Exercise transfer of a successful leaf and recovery from an excessive inverse."""
from __future__ import annotations

import argparse
from dataclasses import replace
from pathlib import Path
import subprocess
import sys
import tempfile

NATIVE = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(NATIVE), str(NATIVE/"checkpoints")]
import demo
import jobs
import render
import test
from compare import propose
from diagnose import diagnose
from engine import Engine, get, need, put
from plan import Shape, pack, prepare


def offline():
    test.rejected(lambda: Shape(1, 1, reserve=True))
    test.rejected(lambda: Shape(10, 1, reserve=True))
    test.rejected(lambda: Shape(100, 1, reserve=True))
    test.rejected(lambda: Shape(10000, 1, reserve=True))
    test.rejected(lambda: Shape(1000, 1, reserve=1))
    test.rejected(lambda: render.conclusions(100, 10, reserve=True))
    test.rejected(lambda: render.conclusions(1000, 4000000001, reserve=True))
    for reserve, exponent in [(False, 31), (True, 32)]:
        shape = Shape(1000, 400000, method="c", reserve=reserve)
        _, code, claims = render.conclusions(shape.length, shape.ticks, reserve=reserve)
        need(len(claims) == 6 and f"Region 4000000000 (1/10^{exponent})" in code, "physical radius")
        need(("reserveRegion" in code) == reserve and ("asReserve" in code) == reserve, "joins")
    print("PASS design limits and radii")


def tables(e, base, spec):
    files = {}
    for side in "FB":
        row = demo.example(e, side)
        if side == "B":
            # Make the inverse roughly 256 times as large, without changing the state.
            row[12:] = [x//256 for x in row[12:]]
        path = base / (side+".bin")
        with path.open("xb") as stream:
            stream.write(pack(row))
            for _ in range(spec.count):
                row, _ = propose(e, base, row, spec.unit, spec.length)
                stream.write(pack(row))
        files[side] = path
    return files


def example(e, base, pieces, symmetric):
    spec = Shape(1000, pieces, unit=2, fan=2, method="alternate", symmetric=symmetric)
    paths = tables(e, base, spec)
    path = paths["B"]
    diag = diagnose(e, path, "B", 1000, spec.count, spec.unit, reserve=True)
    peak = diag["max_proposed_inverse"]
    need(11e9 < peak <= 26e9 and diag["proposed_inverse_cap"] == 26e9, "ineffective control")
    print("Backward maximum proposed inverse on the input rows", peak, flush=True)
    test.rejected(lambda: diagnose(e, path, "B", 1000, spec.count, spec.unit))
    diagnose(e, path, "B", 1000, spec.count, spec.unit, 0, reserve=True)
    old = prepare(base/"old", e, spec, paths)
    new = prepare(base/"new", e, replace(spec, reserve=True), paths)
    mismatch = prepare(base/"other", e, replace(spec, reserve=True, method="c"), paths)
    need(old.key == new.original(), "source identity")
    test.rejected(lambda: jobs.retain(old, mismatch, 0, 1))
    test.rejected(lambda: jobs.retain(new, old, 0, 1))
    test.rejected(lambda: jobs.retain(old, new, 1, 1))
    test.rejected(lambda: jobs.retain(old, new, 0, 2*pieces+1))
    f = spec.part(0, 0)
    original = jobs.run(old, 0, 0)
    try:
        jobs.run(old, 0, 1)
    except ValueError as exc:
        need("is false" in str(exc), "unexpected cause of rejection "+str(exc))
    else:
        raise AssertionError("excessive inverse accepted")
    need(not old.folder(spec.part(0, 1)).exists(), "failed result stored")
    with test.damage(old.folder(f)/"proof.olean"):
        test.rejected(lambda: jobs.retain(old, new, 0, 1))
    first = jobs.retain(old, new, 0, 2*pieces)
    need(first["copied"] == 1 and first["missing_from_original"] == 2*pieces-1, "wrong reuse")
    again = jobs.retain(old, new, 0, 1)
    need(again["existing"] == 1 and not again["copied"], "idempotence")
    copied = jobs.verify(new, f)
    need(copied["carried_from"] == old.key and copied["files"] == original["files"],
         "different artifacts")
    target = new.folder(f)/"record.json"
    put(target, dict(copied, carried_from="0"*64))
    test.rejected(lambda: jobs.verify(new, f))
    put(target, copied)
    cli = [sys.executable, "-I", NATIVE/"sjsu.py", "source", "--out", new.home,
           "--stage", "0", "--id", "0"]
    need(subprocess.check_output(cli) == (old.folder(f)/"Proof.lean").read_bytes(),
         "different original source")
    for level, slot, _ in jobs.records(new.shape):
        jobs.run(new, level, slot)
    res = jobs.status(new.home, audit=True, regenerate=True)
    need(res["carried_leaves"] == 1 and res["compiled_decisions"] == 2*pieces and
         res["years_each_way"] == pieces/2, "wrong scope")
    test.negative_checks(new)
    print("PASS strict rejection, transferred proof, mixed assembly and audit", res)


if __name__ == "__main__":
    q = argparse.ArgumentParser(description=__doc__)
    q.add_argument("--engine", type=Path)
    q.add_argument("--pieces", type=int, default=3, choices=[1, 3])
    q.add_argument("--symmetric", action="store_true")
    args = q.parse_args()
    offline()
    if args.engine:
        with tempfile.TemporaryDirectory() as work:
            example(Engine(args.engine, audit=True), Path(work), args.pieces, args.symmetric)
