#!/usr/bin/env python3
"""Would other column directions of the frame do better? A test on the kept samples of a chart pass.

A binary64 experiment on samples. Nothing here is validated arithmetic or a Lean claim.

`adjust.py` changes the lengths of the columns of a frame. This script also changes their
directions: new frame = old frame times M for a 12 x 12 matrix M near the identity. On the samples
F_t, Z_t of a first chart pass the three norms of the new frame are

  B(M)    = max_t  || F_t M ||                     (largest absolute row sum)
  C(M)    = max_t  || M^-1 F_t^-1 ||               (F_t^-1 from the sampled F_t in binary64)
  H(M, W) = max_{t,k} sum_{a,b} | (M^T (S_tk + sum_j F_t[k,j] W_j) M)_ab |

where S_tk is row k of Z_t as a symmetric matrix and W is the free tensor of the chart. The script
lowers  wB log B + wC log C + wH log H  over M and W by sequential linear programming: each row
sum near a maximum is linearised with the signs of its terms, and a box around the current point
bounds the step. A step is kept if the objective on all fitted samples falls. `--cap-product K`
adds the condition that B C stays below K times its first value.

A fit on samples can follow the sampled dates instead of the orbit. `--holdout` therefore also
fits on every second sample and reports the norms on the samples left out, both ways round. Only
what survives there can be expected at dates between the samples.

`--elasticities eB eC eH` are the responses of the largest radius of a design to the three norms,
as `designs.py --sensitivity` prints them. With them the script reports the estimated change of
that radius, exp(eB dlog B + eC dlog C + eH dlog H).

Usage:
  python3 directions.py --result $W/Z/curvature_fwd_1e9.json --samples $W/Z/first_pass_samples_fwd.bin \\
      --weights 1.27 1.59 0.13 --elasticities -1.27 -1.59 -0.13 --holdout --out results/directions_fwd_1e9.json
Needs scipy.
"""
import argparse
import json
import os
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

import curvature as cv

K, NPAIR, MULT = cv.K, cv.NPAIR, cv.MULT
IA, IB = np.array(cv.PAIRS).T


def norms(Fs, S, G, M, Wo):
    """Frame, inverse and chart in the new coordinates, with their row sums, on the given samples."""
    n = len(Fs)
    FM = Fs @ M
    R = np.linalg.solve(M, G)
    Q = S + (Fs.reshape(n * K, K) @ Wo.reshape(K, K * K)).reshape(n, K, K, K)
    P = M.T @ Q @ M
    return FM, np.abs(FM).sum(axis=2), R, np.abs(R).sum(axis=2), P, np.abs(P).sum(axis=(2, 3))


def top(vals, frac, count):
    """Indices (t, row) of the row sums within `frac` of the largest, at most `count` of them."""
    idx = np.argwhere(vals >= frac * vals.max())
    if len(idx) > count:
        idx = idx[np.argsort(vals[idx[:, 0], idx[:, 1]])[::-1][:count]]
    return idx


def fit(Fs, S, G, Wo, weights, cap_product, iters, box, log=None):
    """Lower the weighted sum of log norms from M = I. Returns M, the tensor and the count of kept steps."""
    n = len(Fs)
    wB, wC, wH = weights
    M = np.eye(K)
    FM, b, R, c, P, h = norms(Fs, S, G, M, Wo)
    cap = None if cap_product is None else np.log(b.max() * c.max() * cap_product) + 1e-9

    def merit(b, c, h):
        over = 0.0 if cap is None else max(0.0, np.log(b.max() * c.max()) - cap)
        return wB * np.log(b.max()) + wC * np.log(c.max()) + wH * np.log(h.max()) + 20 * over

    m0 = m_restart = merit(b, c, h)
    unitW = 1.0 / np.abs(Fs).max(axis=(0, 1))
    nD, nW = K * K, K * NPAIR
    iC, iH, iB = nD + nW, nD + nW + 1, nD + nW + 2          # relative changes of C, H and B
    cost = np.zeros(nD + nW + 3)
    cost[iC], cost[iH], cost[iB] = wC, wH, wB
    kept, t0 = 0, time.time()
    for it in range(iters):
        Bv, Cv, Hv = b.max(), c.max(), h.max()
        rows, cols, vals, rhs = [], [], [], []

        def add(colidx, coef, bound):
            rows.extend([len(rhs)] * len(colidx))
            cols.extend(colidx)
            vals.extend(coef)
            rhs.append(bound)

        for t, i in top(c, 0.88, 700):                      # row i of the inverse: only row i of D enters
            sg = np.sign(R[t, i])
            add(list(i * K + np.arange(K)) + [iC], list(-(R[t] @ sg) / Cv) + [-1.0], 1.0 - c[t, i] / Cv)
        for t, k in top(b, 0.88, 700):
            sg = np.sign(FM[t, k])
            add(list(range(nD)) + [iB], list(np.outer(FM[t, k], sg).ravel() / Bv) + [-1.0], 1.0 - b[t, k] / Bv)
        for t, k in top(h, 0.88, 900):
            sg = np.sign(P[t, k])
            gD = 2.0 * (P[t, k] @ sg)
            gW = np.outer(Fs[t, k], (M @ sg @ M.T)[IA, IB] * MULT)
            add(list(range(nD + nW)) + [iH], list(np.concatenate([gD.ravel(), gW.ravel()]) / Hv) + [-1.0],
                1.0 - h[t, k] / Hv)
        if cap is not None:
            add([iC, iB], [1.0, 1.0], cap - np.log(Bv * Cv))
        A = csr_matrix((vals, (rows, cols)), shape=(len(rhs), nD + nW + 3))
        hi = np.concatenate([np.full(nD, box), np.repeat(box * Hv * unitW / K, NPAIR) / np.tile(MULT, K), [1.0] * 3])
        res = linprog(cost, A_ub=A, b_ub=np.array(rhs), bounds=list(zip(-hi, hi)), method='highs')
        if res.status != 0:
            break
        D = res.x[:nD].reshape(K, K)
        dW = np.zeros((K, K, K))
        dW[:, IA, IB] = dW[:, IB, IA] = res.x[nD:nD + nW].reshape(K, NPAIR)
        Mn = M @ (np.eye(K) + D)
        Mn *= (abs(np.linalg.det(M)) / abs(np.linalg.det(Mn))) ** (1.0 / K)        # keep the common scale
        new = norms(Fs, S, G, Mn, Wo + dW)
        m1 = merit(new[1], new[3], new[5])
        pred = float(cost @ res.x)
        if m1 < m0:
            M, Wo, m0 = Mn, Wo + dW, m1
            FM, b, R, c, P, h = new
            kept += 1
            box = min(box * 1.5, 0.2)
        else:
            box *= 0.4
        if log:
            log('  step %3d: predicted %+.4f, objective %+.4f, B %.4f C %.5g H %.4f, box %.1e, %.0fs' % (
                it, pred, m0, b.max(), c.max(), h.max(), box, time.time() - t0))
        if box < 2e-5 or (m1 == m0 and abs(pred) < 2e-4):
            if m_restart - m0 < 3e-3:
                break
            m_restart, box = m0, 0.01                       # stalled on a kink: open the box again
    return M, Wo, kept


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--result', required=True, help='result (or .partial) of the run that made the samples')
    ap.add_argument('--samples', required=True)
    ap.add_argument('--weights', type=float, nargs=3, required=True, metavar=('WB', 'WC', 'WH'))
    ap.add_argument('--cap-product', type=float, default=None, help='B C at most this multiple of its first value')
    ap.add_argument('--elasticities', type=float, nargs=3, default=None, metavar=('EB', 'EC', 'EH'))
    ap.add_argument('--holdout', action='store_true', help='also fit on every second sample and test on the others')
    ap.add_argument('--iters', type=int, default=400)
    ap.add_argument('--box', type=float, default=0.02)
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    with open(args.result) as f:
        other = json.load(f)
    a = np.fromfile(args.samples).reshape(-1, 1 + K * K + K * NPAIR)
    n, T = len(a), other['years']
    assert abs(abs(a[-1, 0]) - T) < 1e-6 * T, 'the samples do not reach the end of the run'
    Fs = a[:, 1:1 + K * K].reshape(n, K, K).copy()
    Zs = a[:, 1 + K * K:].reshape(n, K, NPAIR)
    S = np.zeros((n, K, K, K))
    S[:, :, IA, IB] = S[:, :, IB, IA] = Zs
    Wp, _, _ = cv.fit_tensor(Fs, Zs)                        # the reweighted fit of curvature.py, old frame
    del a, Zs
    G = np.linalg.inv(Fs)
    W0 = np.zeros((K, K, K))
    W0[:, IA, IB] = W0[:, IB, IA] = Wp
    eye = np.eye(K)

    def triple(data, M, Wo):
        e = norms(*data, M, Wo)
        return {'B': float(e[1].max()), 'C': float(e[3].max()), 'H': float(e[5].max())}

    def change(before, after):
        d = {k: float(np.log(after[k] / before[k])) for k in 'BCH'}
        out = {'B_C': float(np.exp(d['B'] + d['C']) - 1), 'C2_H': float(np.exp(2 * d['C'] + d['H']) - 1)}
        if args.elasticities:
            out['radius_estimate'] = float(np.exp(sum(e * d[k] for e, k in zip(args.elasticities, 'BCH'))) - 1)
        return out

    res = {'model': other['model'], 'log10_years': other['log10_years'], 'years': T,
           'direction': other['direction'], 'samples_of': other['basis'], 'samples': n,
           'weights_log_B_C_H': args.weights, 'cap_product': args.cap_product,
           'elasticities_B_C_H': args.elasticities, 'fits': []}
    parts = [('all', slice(None), None)]
    if args.holdout:
        parts += [('even', slice(0, None, 2), slice(1, None, 2)), ('odd', slice(1, None, 2), slice(0, None, 2))]
    for name, use, rest in parts:
        data = (Fs[use], S[use], G[use])
        print('%s samples (%d)' % (name, len(data[0])), flush=True)
        M, Wo, kept = fit(*data, W0, args.weights, args.cap_product, args.iters, args.box,
                          log=(lambda s: print(s, flush=True)) if args.verbose else None)
        rec = {'fitted_on': name, 'samples': len(data[0]), 'steps_kept': kept,
               'before': triple(data, eye, W0), 'after': triple(data, M, Wo),
               'largest_off_diagonal_of_M': float(np.abs(M - np.diag(np.diag(M))).max()), 'M': M.tolist()}
        rec['change'] = change(rec['before'], rec['after'])
        line = lambda tag, x, y, ch: print('  %-9s B %.4f -> %.4f, C/T %.4f -> %.4f, H %.4f -> %.4f; B C %+.1f%%, C^2 H %+.1f%%%s' % (
            tag, x['B'], y['B'], x['C'] / T, y['C'] / T, x['H'], y['H'], 100 * ch['B_C'], 100 * ch['C2_H'],
            ', radius %+.1f%%' % (100 * ch['radius_estimate']) if 'radius_estimate' in ch else ''), flush=True)
        line('fitted:', rec['before'], rec['after'], rec['change'])
        if rest is not None:
            held = (Fs[rest], S[rest], G[rest])
            rec['held_out_before'], rec['held_out_after'] = triple(held, eye, W0), triple(held, M, Wo)
            rec['held_out_change'] = change(rec['held_out_before'], rec['held_out_after'])
            line('held out:', rec['held_out_before'], rec['held_out_after'], rec['held_out_change'])
        res['fits'].append(rec)
    if args.out:
        with open(args.out, 'w') as f:
            json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
