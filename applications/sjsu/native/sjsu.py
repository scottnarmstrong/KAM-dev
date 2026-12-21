#!/usr/bin/env python3
"""Explicit opt-in Lean proof jobs. No scheduler commands or network requests."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import engine
from engine import Engine, HERE, PURE, need
import jobs
import million
from plan import BLOCK, Plan, Shape, prepare


def check_examples():
    for item in (million.block("F", 0), million.block("B", 0), million.conclusions(1)):
        jobs.check_code(jobs.source_file(HERE, item[0]), item[1])


def smoke(e):
    tag = "SJSUNative.Smoke"
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        f = jobs.source_file(work, tag)
        f.parent.mkdir()
        f.write_bytes(jobs.source_file(HERE, tag).read_bytes())
        log, cost = e.compile(work, tag, {}, True)
        names = ["checked", "physical", "exactOrbit"]
        rows = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", log, re.S)
        need([k for k, _ in rows] == [tag + "." + n for n in names], "missing smoke reports")
        expected = PURE | {n + "._native.native_decide.ax_1_1" for n in ("forward", "backward")}
        for name, row in rows:
            values = [x.strip() for x in row.split(",")]
            need(len(values) == len(expected) and set(values) == expected, "assumptions of " + name)
        return dict(years_each_way=1, reports=log, timing=cost, engine=e.key)


def details(plan):
    s = plan.shape
    return dict(plan=plan.key, stages=s.jobs, ticks_each_way=s.ticks,
                target_years_each_way=s.ticks/4, shape=vars(s),
                external_generator=plan.engine.proposer)


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_subparsers(dest="action", required=True)
    for name in ("build", "smoke", "prepare", "job", "source", "show", "status", "audit", "retain"):
        cmd = modes.add_parser(name)
        if name in ("prepare", "build", "smoke"):
            cmd.add_argument("--engine", type=Path, required=True)
        if name not in ("build", "smoke"):
            cmd.add_argument("--out", type=Path, required=True)
        if name == "build":
            cmd.add_argument("--kam", type=Path, default=HERE.parents[2])
            cmd.add_argument("--with-c", action="store_true")
            cmd.add_argument("--with-refined", action="store_true",
                             help="also build a refined generator for ten billion years")
            cmd.add_argument("--with-rust", action="store_true",
                             help="include C/GMP with the optional Rust variation step")
        if name == "prepare":
            cmd.add_argument("--million-years", type=int, required=True, choices=[1, 10, 100, 1000, 10000],
                             help="select theorem and tolerances, duration comes from --pieces")
            cmd.add_argument("--pieces", type=int, required=True, help="number in EACH direction")
            cmd.add_argument("--unit", type=int, default=BLOCK, help="quarter years per piece")
            cmd.add_argument("--fan", type=int, default=16)
            cmd.add_argument("--method", choices=("direct", "c", "auto", "alternate"),
                             default="direct")
            arith = cmd.add_mutually_exclusive_group()
            arith.add_argument("--refined", action="store_true",
                               help="supply refined weights and use the batched ten-billion-year test")
            arith.add_argument("--symmetric", action="store_true",
                             help="use the proved equivalent interval test for longer plans")
            arith.add_argument("--batched", action="store_true",
                               help="group signed coefficients in fours in the symmetric test")
            cmd.add_argument("--billion-reserve", action="store_true",
                             help="allow 26 billion inverse row sum at physical radius 10^-32")
            cmd.add_argument("--forward", type=Path)
            cmd.add_argument("--backward", type=Path)
        if name in ("job", "source"):
            cmd.add_argument("--stage", type=int, required=True)
            cmd.add_argument("--id", type=int, required=True)
        if name == "retain":
            cmd.add_argument("--original", required=True, type=Path)
            cmd.add_argument("--first", type=int, default=0, help="first leaf slot, inclusive")
            cmd.add_argument("--stop", type=int, help="last leaf slot, exclusive")
        if name == "audit":
            cmd.add_argument("--regenerate", action="store_true",
                             help="also reproduce and hash every C proposal")
    return p.parse_args()


def execute(args):
    check_examples()
    a = args.action
    if a == "build":
        need(not args.with_refined or args.with_c or args.with_rust,
             "choose --with-c or --with-rust for --with-refined")
        engine.build(args.kam, args.engine, args.with_c, args.with_rust)
        e = Engine(args.engine, audit=True)
        if args.with_refined:
            import refined
            refined.build(e)
            refined.attach(e, audit=True)
        return dict(engine=e.key, compiled=len(e.data["modules"]), with_c=e.emit is not None,
                    with_rust=e.data["with_rust"])
    if a == "smoke":
        return smoke(Engine(args.engine, audit=True))
    if a == "prepare":
        s = Shape(args.million_years, args.pieces, args.unit, args.fan, args.method,
                  symmetric=args.symmetric, reserve=args.billion_reserve, batched=args.batched,
                  refined=args.refined)
        tabs = {d: path for d, path in [("F", args.forward), ("B", args.backward)] if path}
        return details(prepare(args.out, Engine(args.engine, audit=True), s, tabs))
    if a == "retain":
        src = Plan(args.original, audit=True)
        dst = Plan(args.out, audit=True)
        stop = args.stop if args.stop is not None else dst.shape.jobs[0]
        return jobs.retain(src, dst, args.first, stop)
    if a == "show":
        return details(Plan(args.out))
    if a == "source":
        plan = Plan(args.out)
        piece = plan.shape.part(args.stage, args.id)
        method = plan.shape.options(piece)[0]
        if plan.folder(piece).exists():
            info = jobs.verify(plan, piece)
            return plan.proof(piece, info["method"], carried_from=info.get("carried_from"))[1]
        return plan.proof(piece, method)[1]
    if a == "job":
        return jobs.run(Plan(args.out), args.stage, args.id)
    if a == "status":
        return jobs.status(args.out)
    if a == "audit":
        return jobs.status(args.out, audit=True, regenerate=args.regenerate)
    raise ValueError("unrecognized command")


if __name__ == "__main__":
    try:
        result = execute(cli())
        if isinstance(result, str):
            print(result, end="")
        else:
            print(json.dumps(result, sort_keys=True))
    except (ValueError, KeyError, OSError) as exc:
        sys.exit("SJSU check failed: " + str(exc))
