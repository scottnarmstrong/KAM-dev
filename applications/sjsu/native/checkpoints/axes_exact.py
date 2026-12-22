#!/usr/bin/env python3
"""Compute rational matrix norms on saved binary64 pilot samples. No integration."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import axes
from axes import need, sha


def matrix(values):
    need(len(values) == 144, "matrix size")
    return [values[k:k+12] for k in range(0, 144, 12)]


def multiply(x, y):
    cols = list(zip(*y, strict=True))
    return [[sum(a*b for a, b in zip(row, col, strict=True)) for col in cols] for row in x]


def eye(s):
    return [[int(i == j)*s for j in range(12)] for i in range(12)]


def inverse(x):
    """Integer P and p with X P = p I. Check the identity after elimination."""
    rows = [a+b for a, b in zip(x, eye(1), strict=True)]
    p = 1
    for j in range(12):
        if not rows[j][j]:
            k = next((i for i in range(j+1, 12) if rows[i][j]), None)
            need(k is not None, "singular sample")
            rows[j], rows[k] = rows[k], rows[j]
        pivot = rows[j][j]
        right = rows[j][j+1:]
        for i, row in enumerate(rows):
            if i != j:
                b = row[j]
                row[j+1:] = [(a*pivot-b*c)//p for a, c in zip(row[j+1:], right, strict=True)]
        p = pivot
    result = [r[12:] for r in rows]
    need(p and multiply(x, result) == eye(p), "integer inverse check failed")
    return result, p


def dyadic(values):
    """Exact common denominator for the sum of each binary64 entry and its carry."""
    need(len(values) == 288, "expected heads and carries")
    parts = [x.as_integer_ratio() for x in values]
    d = max(q for _, q in parts)
    whole = [p*(d//q) for p, q in parts]
    return matrix([a+b for a, b in zip(whole[:144], whole[144:], strict=True)]), d


def norm(x, denominator):
    return Fraction(max(sum(map(abs, row)) for row in x), abs(denominator))


class Change:
    """The pilot starts with A / 2^60. The proposed frame starts with D / 2^60."""
    def __init__(self, a, d):
        ai, self.r = inverse(a)
        di, self.s = inverse(d)
        self.right = multiply(ai, d)
        self.left = multiply(di, a)

    def at(self, x, q):
        # Pilot matrix = X/q. Evaluate (X/q)(A^-1 D) and (D^-1 A)(q X^-1).
        xi, p = inverse(x)
        b = norm(multiply(x, self.right), q*self.r)
        c = norm(multiply(self.left, xi), self.s*p)*q
        return b, c


def bounds(report):
    result = {}
    for key, (x, t) in report.items():
        result[key] = dict(numerator=str(x.numerator), denominator=str(x.denominator),
                           value=float(x), year=t)
    return result


def compare(path, basis, length, side, app=None):
    need(length in axes.LENGTHS and side in ("F", "B"), "bad plan")
    data = SimpleNamespace(app=app or axes.HERE.parents[1]/"validated")
    seed = axes.example(data, side)
    values, digest = axes.load(basis)
    initial = axes.signed_seed(seed, side)[12:]
    need(all(x % (1 << 36) == 0 for x in initial), "pilot not on 60-bit grid")
    start = matrix([x >> 36 for x in initial])
    d = matrix(values)
    change = Change(start, d)
    peaks = {"B": (Fraction(0), 0), "C": (Fraction(0), 0)}
    key = sha(path)
    with path.open("rb") as f:
        count, span = axes.header(f, side, length)
        for i in range(count+1):
            t = i*span
            line = f.readline(axes.resample.MAX_LINE+1)
            if i == 0:
                axes.resample.initial(line, seed, side)
            _, values = axes.resample.anchor(line, t)
            x, q = dyadic(values)
            b, c = change.at(x, q)
            if not i:
                need(b == norm(d, axes.UNIT), "wrong initial matrix")
            for k, v in (("B", b), ("C", c)):
                if v > peaks[k][0]:
                    peaks[k] = v, t
        need(not f.read(1), "extra pilot data")
    need(sha(path) == key and sha(basis) == digest, "changed input")
    return dict(side=side, years=count*span, samples=count+1, snapshots=key, axes=digest,
                peaks=bounds(peaks), BC_over_T=float(peaks["B"][0]*peaks["C"][0]/(count*span)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--side", required=True, choices=["F", "B"])
    parser.add_argument("--million-years", type=int, required=True, choices=axes.LENGTHS)
    parser.add_argument("--axes", type=Path, required=True)
    parser.add_argument("--snapshots", type=Path, required=True)
    a = parser.parse_args()
    print("Rational arithmetic on stored samples only. No orbit proof.", file=sys.stderr)
    result = compare(a.snapshots, a.axes, a.million_years, a.side)
    result["target"] = axes.target(dict(years=result["years"],
                                       B=result["peaks"]["B"]["value"],
                                       C=result["peaks"]["C"]["value"]), a.million_years)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
