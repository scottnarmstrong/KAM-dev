#!/usr/bin/env python3
"""Check the staged scalar inequalities with fractions, without running a trajectory."""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import budget

EIGHT = (11361, 11859, 12436, 13118, 13947, 14995, 16408, 18558, 24500)
TEN = (1052, 1317, 1653, 2081, 2632, 3351, 4306, 5612, 7490, 10492, 19100)
SCHEDULES = {"10staged": (7, 17, EIGHT), "100staged": (8, 19, EIGHT),
             "1000staged": (9, 21, EIGHT), "10000staged": (10, 24, TEN)}


def settings(key):
    power, radius, nodes = SCHEDULES[key]
    years = 10**power
    # Inverse and residual limits use the entire horizon, even on shorter intervals.
    p = dict(state=Q(3, 10**42), first=Q(8, 10**22), join=Q(1, 10**11),
             frame=3, peak=999*years//100, inverse=10*years, bend=1, second=Q(1, 10**10),
             radius=Q(1, 10**radius))
    return years, tuple(Q(n, 10**6*years) for n in nodes), p


def check(years, nodes, limits):
    if type(years) is not int or years <= 0 or len(nodes) < 2:
        raise ValueError("invalid duration or radius list")
    span, extra = divmod(4*years, len(nodes)-1)
    if extra:
        raise ValueError("unequal stage lengths")
    return [budget.window(steps=span, start=r, cap=R, **limits)
            for r, R in zip(nodes, nodes[1:])]


def linear_floor(years, limits):
    """Fraction of the upper radius from two linear terms before contraction costs."""
    c = limits["inverse"]
    return (4*years*c*Q(4, 15)*limits["first"] + years//2500*c*Q(12, 2**62))


def report(key, measured, detail):
    years, nodes, p = settings(key)
    records = check(years, nodes, p)
    whole = check(years, (nodes[0], nodes[-1]), p)[0]
    if not all(all(z["tests"].values()) for z in records):
        raise ValueError("failed scalar comparison "+key)
    worst = max(z["used"] for z in records)
    print(f"{key}    {years:,} years each way    physical radius {float(p['radius']):.0e}")
    print(f"  {len(records)} stages of {years//len(records):,} years each")
    print(f"  Entry fraction at the epoch {float(records[0]['entry']):.9f}")
    print(f"  Largest growth fraction rounded up to 1e-9  {math.ceil(10**9*worst)/1e9:.9f}")
    print(f"  One stage with the same endpoints would use {float(whole['used']):.3%}")
    print(f"  Linear terms alone charge at least {float(linear_floor(years, p)):.3%} "
          "of a single upper radius")
    if detail:
        for i, z in enumerate(records, 1):
            print(f"    stage {i:2}  {float(z['used']):.6%} of available increment"
                  f"  contraction {float(z['rate']):.5f}")
    if measured:
        b, c, h = measured
        lo, hi, sq, ok = budget.scaling(frame=b, inverse=c*years, bend=h,
                                        target=p | {"inverse": p["peak"]})
        print("  Ideal common scale possible" if ok else "  No common scale for these bounds")
        print(f"  Need {lo} <= scale <= {hi} and scale^2 <= {sq}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--design", choices=SCHEDULES, help="by default check all four schedules")
    parser.add_argument("--detail", action="store_true", help="show individual stages")
    parser.add_argument("--measured", nargs=3, type=Q, metavar=("B", "C/T", "H"),
                        help="also test ideal rescaling against the proposed inverse cap")
    a = parser.parse_args()
    for name in [a.design] if a.design else SCHEDULES:
        report(name, a.measured, a.detail)
    print("Scalar inequalities only. No path, frame, chart, residual or rounding was checked.")
