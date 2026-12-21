#!/usr/bin/env python3
"""Check or join quadratic certificates. One step is one quarter year."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import batch
import generate
import inputs
from generate import DESIGNS, Span
from runtime import Runtime, get, need


def named(root, name):
    need(name.startswith("SJSUNative.Q") and Path(name).name == name, "invalid proof label")
    s = Span(**get(root / name / "record.json")["span"])
    need(name == s.tag, "incorrect label")
    return s


def series(rt, root, design, side, start, x, end, unit, target=None, **options):
    """Make a consecutive run with a balanced join tree and exact internal joins."""
    need(side in ("F", "B") and 0 < unit <= 10000 and (end-start) % unit == 0, "piece size")
    span = Span(design, side, start, end)

    def visit(s, pin, goal):
        if s.size == unit:
            r = batch.leaf(rt, root, s, pin, goal, **options)
            return batch.get_pins(root / s.tag, r)[1]
        cut = s.start + (s.size // unit // 2)*unit
        a, b = Span(design, side, s.start, cut), Span(design, side, cut, s.end)
        last = visit(b, visit(a, pin, None), goal)
        batch.join(rt, root, a, b)
        return last

    visit(span, x, target)
    return span


def example(rt, root, steps, unit, options):
    need(0 < steps <= 128, "the example covers at most 32 years per direction")
    a, b = [series(rt, root, "1000", side, 0, inputs.example(side), steps, unit, **options)
            for side in "FB"]
    batch.join(rt, root, a, b)
    return generate.union(a, b)


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_subparsers(dest="action", required=True)
    for mode in ("example", "series", "join", "audit"):
        cmd = modes.add_parser(mode)
        cmd.add_argument("--runtime", type=Path, required=True)
        cmd.add_argument("--out", type=Path, required=True)
        if mode in ("example", "series"):
            cmd.add_argument("--unit", type=int, default=128 if mode == "example" else 250)
            cmd.add_argument("--terms", type=int, default=28, help="edge polynomial length")
            cmd.add_argument("--order", type=int, default=13, help="acceleration polynomial length")
            cmd.add_argument("--retry", action="store_true", help="use longer first-order data")
        if mode == "example":
            cmd.add_argument("--steps", type=int, default=128)
        if mode == "series":
            cmd.add_argument("--design", choices=DESIGNS, required=True)
            cmd.add_argument("--side", choices=["F", "B"], required=True)
            cmd.add_argument("--start", type=int, required=True, help="index of first quarter year")
            cmd.add_argument("--end", type=int, required=True, help="exclusive index")
            cmd.add_argument("--input", type=Path, required=True, help="initial .pin")
            cmd.add_argument("--target", type=Path, help="required right .pin, checked by Lean")
        if mode == "join":
            cmd.add_argument("left")
            cmd.add_argument("right")
        if mode == "audit":
            cmd.add_argument("name")
            cmd.add_argument("--regenerate", action="store_true")
    args = p.parse_args()
    root = args.out.resolve()
    rt = Runtime(args.runtime, audit=True)
    if args.action in ("example", "series"):
        opts = dict(terms=args.terms, order=args.order, retry=args.retry)
        if args.action == "example":
            s = example(rt, root, args.steps, args.unit, opts)
        else:
            target = inputs.Pin.read(args.target) if args.target else None
            s = series(rt, root, args.design, args.side, args.start, inputs.Pin.read(args.input),
                       args.end, args.unit, target, **opts)
    elif args.action == "join":
        a, b = named(root, args.left), named(root, args.right)
        s = generate.union(a, b)
        batch.join(rt, root, a, b)
    else:
        s = named(root, args.name)
    cost = batch.audit(rt, root, s, getattr(args, "regenerate", False))
    print(json.dumps(dict(name=s.tag, steps=s.size, direction=s.side, cpu_seconds=cost), indent=2))


if __name__ == "__main__":
    cli()
