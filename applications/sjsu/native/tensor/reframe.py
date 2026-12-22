#!/usr/bin/env python3
"""Express an epoch chart in another supplied basis. No integration or proof."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "checkpoints")]
import inputs
import axes
from axes import need
from axes_exact import inverse, matrix, multiply
import plan


def initial(pin, side):
    """Pins already contain the backward signs. Axes files use physical signs."""
    row = pin.frame()
    need(row[:12] == inputs.base(side)[:12], "wrong initial state or direction")
    return row


def transform(pin, target):
    """Compute each M^T Z_i M, where A M = D on the signed 96-bit grid."""
    old, new = pin.frame(), plan.unpack(target)
    need(old[:12] == new[:12], "changed center")
    a, d = matrix(old[12:]), matrix(new[12:])
    ai, den = inverse(a)
    inverse(d)
    m = multiply(ai, d)
    mt = list(zip(*m, strict=True))
    values = inputs.decode(pin.chart)
    out = []
    for k in range(12):
        z = [[0]*12 for _ in range(12)]
        for r, (i, j) in enumerate(inputs.PAIRS):
            z[i][j] = z[j][i] = values[78*k+r]
        w = multiply(multiply(mt, z), m)
        out.extend(round(Fraction(w[i][j], den*den)) for i, j in inputs.PAIRS)
    return inputs.Pin(target, inputs.encode(out))


def change(pin, side, values, numerator, denominator):
    """Scale columns uniformly, then use the actual rounded frame for the tensor."""
    row = initial(pin, side)
    need(0 < numerator <= 2**60 and 0 < denominator <= 2**60, "invalid scale")
    frame = plan.unpack(axes.epoch(row, side, values))[12:]
    scaled = [round(Fraction(y*numerator, denominator)) for y in frame]
    need(all(abs(x) < 2**127 for x in scaled), "frame outside signed storage")
    return transform(pin, plan.pack(row[:12]+scaled))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input", type=Path, required=True, help="old epoch .pin")
    p.add_argument("--axes", type=Path, required=True, help="new physical basis times 2^60")
    p.add_argument("--side", choices=["F", "B"], required=True)
    p.add_argument("--scale", type=int, nargs=2, default=[1, 1], metavar=("NUM", "DEN"))
    p.add_argument("--out", type=Path, required=True)
    opt = p.parse_args()
    pin = inputs.Pin.read(opt.input)
    values, digest = axes.load(opt.axes)
    result = change(pin, opt.side, values, *opt.scale)
    with opt.out.open("xb") as f:
        f.write(result.data())
    print(json.dumps(dict(side=opt.side, axes=digest, scale=opt.scale, source=pin.digest(),
                          pin=result.digest(), epoch_H=inputs.magnitude(
                              inputs.decode(result.chart))/2**96), indent=2))


if __name__ == "__main__":
    main()
