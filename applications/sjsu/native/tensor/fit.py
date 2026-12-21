#!/usr/bin/env python3
"""Propose the initial quadratic array by a short least-squares fit. No proof here."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
import tempfile

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import batch
import inputs
from generate import Span
from runtime import Runtime, need
import plan

WEIGHTS = np.array([1+(i != j) for i, j in inputs.PAIRS])
UNIT = 2.**-96


def observations(folder, x, n, terms, order):
    """Read the vertices, leaving out the higher coefficients. Stream one step at a time."""
    f = np.empty((n+1, 12, 12))
    z = np.empty((n+1, 12, 78))
    f[0] = np.asarray(x.frame()[12:], dtype=float).reshape(12, 12) * UNIT
    with (folder / "proposal.txt").open("rb") as first, (folder / "extra").open("rb") as second:
        for i in range(n):
            p, m = (c-33 for c in first.read(2))
            need(0 < m <= 47 and m <= p <= 79, "bad first-order lengths")
            first.seek(30*(18*p+24)+20*(90*m+144), 1)
            values = inputs.decode(first.read(2880))
            f[i+1] = np.asarray(values, dtype=float).reshape(12, 12) * UNIT
            need(second.read(2) == bytes([terms+33, order+35]), "bad second-order lengths")
            second.seek(20*24*terms, 1)
            size = 20*(order+2)
            tape = second.read(468*size)
            need(len(tape) == 468*size, "truncated second-order data")
            values = inputs.decode(b"".join(tape[k:k+40] for k in range(0, len(tape), size)))
            z[i] = np.asarray(values, dtype=float).reshape(78, 6, 2).T.reshape(12, 78) * UNIT
        need(not first.read(1) and not second.read(1), "extra input")
    values = inputs.decode((folder / "next").read_bytes())
    z[n] = np.asarray(values, dtype=float).reshape(12, 78) * UNIT
    return f, z


def row(matrix):
    return float(np.max(np.sum(np.abs(matrix), axis=-1)))


def solve(f, z):
    """Minimize the sum of squared entries of Z(t)+F(t)W over the sampled times."""
    q, r = np.linalg.qr(f.reshape(-1, 12), mode="reduced")
    w = np.linalg.solve(r, -q.T @ z.reshape(-1, 78))
    need(np.isfinite(w).all(), "invalid fit")
    return f[0] @ w, z + f @ w


def probe(rt, span, x, terms=28, order=13):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        batch.run_leaf(rt, folder, span, x, terms, order, False)
        return observations(folder, x, span.size, terms, order)


def suggest(rt, span, tick, numerator, denominator, terms=28, order=13):
    need(0 < numerator <= denominator, "scale must be in (0,1]")
    x = inputs.Pin(plan.pack(tick), inputs.encode([0]*inputs.ENTRIES))
    f, z = probe(rt, span, x, terms, order)
    m, pred = solve(f, z)
    scale = numerator/denominator
    values = [*tick[:12], *(v*numerator//denominator for v in tick[12:])]
    cell = inputs.encode(int(round(v*scale**2/UNIT)) for v in m.ravel())
    out = inputs.Pin(plan.pack(values), cell)
    ff, zz = probe(rt, span, out, terms, order)
    return out, dict(unadjusted=row(z*WEIGHTS), fitted=row(pred*WEIGHTS), frame=row(ff),
                     inverse=row(np.linalg.inv(ff)), rerun=row(zz*WEIGHTS),
                     disagreement=row((zz-pred*scale**2)*WEIGHTS))


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--runtime", type=Path, required=True)
    p.add_argument("--side", choices=["F", "B"], required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--steps", type=int, default=128)
    p.add_argument("--tick", type=Path, help="one binary tick, default is the example basis")
    p.add_argument("--scale", type=int, nargs=2, default=[15, 16], metavar=("NUM", "DEN"))
    args = p.parse_args()
    tick = plan.unpack(args.tick.read_bytes()) if args.tick else inputs.base(args.side)
    s = Span("1000", args.side, 0, args.steps)
    pin, data = suggest(Runtime(args.runtime, audit=True), s, tick, *args.scale)
    with args.out.open("xb") as stream:
        stream.write(pin.data())
    print("Unvalidated fit", data)


if __name__ == "__main__":
    cli()
