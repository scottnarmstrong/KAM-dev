"""Compose sampled affine maps and fit the initial tensor. None of this is trusted."""
from __future__ import annotations

from fractions import Fraction
from itertools import chain

from engine import need

BITS = 160
ONE = 1 << BITS
ROW = 24 * 12 * (12+78)
TICK = 1 << 96


def decode(raw):
    need(len(raw) == ROW, "invalid response length")
    entries = [int.from_bytes(raw[i:i+24], "little", signed=True) for i in range(0, ROW, 24)]
    return [entries[i:i+90] for i in range(0, len(entries), 90)]


def identity():
    return [[ONE*int(i == j) for j in range(90)] for i in range(12)]


def product(row, cols, shift):
    """Apply one row of a local map to a matrix of starting values."""
    left = row[:12]
    base = row[12:]
    change = [sum(a*b for a, b in zip(left, c, strict=True)) >> BITS for c in cols]
    need(len(change) == shift+78, "incorrect matrix")
    return change[:shift]+[a+b for a, b in zip(change[shift:], base, strict=True)]


def step(local, start):
    """Return A_local times the accumulated matrix, adding the local forcing."""
    shift = len(start[0])-78
    need(shift in (0, 12) and len(start) == len(local) == 12, "matrix sizes")
    cols = list(zip(*start, strict=True))
    result = [product(r, cols, shift) for r in local]
    need(all(abs(x).bit_length() <= 256 for r in result for x in r), "map growth too large")
    return result


def accumulate(gram, rows):
    """Add P^T [P, Q] for a sample at which the chart is P Z0 + Q."""
    for r in rows:
        for i, x in enumerate(r[:12]):
            g = gram[i]
            for j, y in enumerate(r):
                g[j] += x*y


def solve(gram):
    """Solve 12 simultaneous rows with 78 right hand sides by fraction-free elimination."""
    rows = [r[:] for r in gram]
    last = 1
    for i, r in enumerate(rows):
        pivot = r[i]
        need(pivot > 0, "the fit must include a full-rank epoch")
        for t in rows[i+1:]:
            b = t[i]
            for j in range(i+1, 90):
                t[j], rem = divmod(pivot*t[j] - b*r[j], last)
                need(rem == 0, "non-integral elimination")
        last = pivot
    answer = []
    for i in reversed(range(12)):
        r = rows[i]
        v = [Fraction(-x) for x in r[12:]]
        for k, solved in enumerate(answer):
            v = [u-r[11-k]*a for u, a in zip(v, solved, strict=True)]
        answer.append([a/r[i] for a in v])
    # Round once to the same grid used by the endpoint checker.
    return [[round(x*TICK) << 64 for x in v] for v in reversed(answer)]


def fit(groups, sample_every=1):
    """Within each block, all saved maps act on the same initial value."""
    need(sample_every >= 1, "invalid sample spacing")
    gram = [[0]*90 for _ in range(12)]
    left = identity()
    accumulate(gram, left)
    count = 0
    used = 1
    for group in groups:
        need(group, "no terminal map")
        for k, a in enumerate(group):
            count += 1
            if count % sample_every == 0 or k+1 == len(group):
                right = step(a, left)
                if count % sample_every == 0:
                    accumulate(gram, right)
                    used += 1
        left = right
    need(count > 0, "no maps")
    if count % sample_every:
        accumulate(gram, left)
        used += 1
    return solve(gram), used


def values(matrix):
    need(len(matrix) == 12 and all(len(r) == 78 for r in matrix), "invalid chart")
    return [v >> 64 for v in chain.from_iterable(matrix)]


def start(chart):
    need(len(chart) == 936, "invalid chart")
    return [[x << 64 for x in chart[i:i+78]] for i in range(0, len(chart), 78)]
