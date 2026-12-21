#!/usr/bin/env python3
"""Propose a dyadic frame by diagonal equilibration and one-column shears.

Only the rounded integers become proposals. The validator checks them along
the actual orbit, independently of this fit and its floating-point samples.
"""
import math
import sys

import numpy as np


def maxnorm(frames):
    return float(np.sum(abs(frames), axis=-1).max())


def start(x):
    n, m, _ = x.shape
    stack = np.vstack((x.reshape(-1, m)/math.sqrt(n), .5*x[0]))
    _, singular, vh = np.linalg.svd(stack, full_matrices=False)
    a = vh.T/singular
    _, _, vh = np.linalg.svd(x[0]@a, full_matrices=False)
    return a@vh.T[:, ::-1]


def balance(x, a, cap):
    frames = x@a
    inverses = np.linalg.inv(frames)
    factors = np.sum(abs(inverses), axis=2).max(axis=0)/cap
    return a*factors, frames*factors, inverses/factors[None, :, None]


def score(s):
    # Include near-maximal rows so a change can help even if a single
    # bottleneck would still attain the same maximum.
    peak = float(s.max())
    a = s*s
    a *= a
    a *= a
    return .4*peak + .6*float(a@a/len(a))**(1/16)


def step(x, a, cap, reverse):
    m = x.shape[1]
    a, frames, inverses = balance(x, a, cap)
    # Contiguous arrays of columns and rows. Divide the inverse by its cap.
    z = np.ascontiguousarray(frames.reshape(-1, m).T)
    w = np.ascontiguousarray(inverses.transpose(1, 0, 2)/cap)
    total = abs(z).sum(axis=0)
    best = score(total)
    changes = 0

    def move(i, j):
        nonlocal best, total, changes
        u, v = z[i], z[j]
        wi, wj = w[i], w[j]
        mag = abs(u)
        fixed = total-mag-abs(v)

        def trial(t):
            scale = float(abs(wi-t*wj).sum(axis=1).max())
            rows = fixed+scale*mag+abs(v+t*u)
            return score(rows), scale, t

        # Both cost terms are convex in this one shear parameter.
        left, right = -1.25, 1.25
        phi = (math.sqrt(5)-1)/2
        p = trial(right-phi*(right-left))
        q = trial(left+phi*(right-left))
        for _ in range(14):
            if p[0] < q[0]:
                right, q = q[2], p
                p = trial(right-phi*(right-left))
            else:
                left, p = p[2], q
                q = trial(left+phi*(right-left))
        val, scale, t = min(p, q)
        if val+1e-10 >= best:
            return
        best = val
        a[:, j] += t*a[:, i]
        a[:, i] *= scale
        z[j] += t*u
        z[i] *= scale
        w[i] = (wi-t*wj)/scale
        total = fixed+abs(z[i])+abs(z[j])
        changes += 1

    order = range(m-1, -1, -1) if reverse else range(m)
    for i in order:
        for j in order:
            if i != j:
                move(i, j)
    # Invert the matrices again to avoid accumulating errors.
    a, _, _ = balance(x, a, cap)
    return a, changes


def describe(x, a):
    frames = x@a
    return dict(B=maxnorm(frames), C=maxnorm(np.linalg.inv(frames)),
                score=score(abs(frames).sum(axis=2).ravel()))


def fit(x, years, cap, cycles, subsample):
    train = x[::subsample]
    holdout = np.delete(x, np.arange(0, len(x), subsample), axis=0)
    a, _, _ = balance(train, start(train), cap)
    log = []
    n = 0
    for i in range(cycles+1):
        if i:
            a, n = step(train, a, cap, i%2 == 0)
        row = dict(cycle=i, changes=n, fit=describe(train, a))
        if len(holdout):
            row["check"] = describe(holdout, a)
        log.append(row)
        print("cycle", i, "train", row["fit"]["B"], "held out",
              row.get("check", {}).get("B"), file=sys.stderr, flush=True)
    _, frames, _ = balance(x, a, cap)
    dyadic = np.rint(frames[0]*2.**60)
    if not (np.all(np.isfinite(dyadic)) and abs(dyadic).max() < 2.**62):
        raise ValueError("invalid result")
    a0 = np.linalg.solve(x[0], dyadic*2.**-60)
    final = describe(x, a0)
    final["BC_over_T"] = final["B"]*final["C"]/years
    return dyadic.astype(np.int64), dict(years=years, samples=len(x), C=cap, subsample=subsample,
                                        iterations=log, rounded=final)
