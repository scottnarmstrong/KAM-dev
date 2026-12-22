#!/usr/bin/env python3
"""A floor for the sampled norm of the quadratic chart, whatever tensor is chosen.

The chart at the epoch is free: Z(t) + F(t) W solves the same equation for every constant W.
curvature.fit_tensor lowers the largest sampled row sum by reweighted least squares, which is a
heuristic. This script bounds from below what any W can reach on the same samples.

The largest row sum over a subset of the sampled rows is at most the largest over all of them.
So the exact minimum over W for a subset bounds every W on all samples from below. For a subset
that minimum is a linear program:

    minimize t   subject to   sum_p m_p u_p(k,r) <= t,   |Z_k[r,p] + (F_k W)[r,p]| <= u_p(k,r)

over the rows (k, r) of the subset, with m_p = 1 on diagonal pairs and 2 elsewhere. The subset
holds the rows with the largest sums under the fitted tensor, at most one per row index and four
consecutive samples.

Floating-point linear programming (HiGHS through scipy). Nothing is integrated and nothing is
proved. The samples file is the kept `.samples.bin` of a first pass, as for refit.py.

Usage:
    python3 chartbound.py --result CURVATURE.json --samples first_pass_samples.bin \
        --basis results/basis_fwd_1e9.json --rows 250 --out results/chartbound_fwd_1e9.json
"""
import argparse
import json
import os
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

import curvature as cv

K, NPAIR, MULT = cv.K, cv.NPAIR, cv.MULT


def subset_minimum(F, Z):
    """Exact minimum over W of the largest row sum of Z[i] + F[i] W, for rows F (m x K), Z (m x NPAIR)."""
    m = len(F)
    nw, nu = K * NPAIR, m * NPAIR
    i, p, j = np.meshgrid(np.arange(m), np.arange(NPAIR), np.arange(K), indexing='ij')
    row = (i * NPAIR + p).ravel()                              # one row per (i, p) and sign
    wcol = (j * NPAIR + p).ravel()                             # W[j, p]
    coef = np.broadcast_to(F[:, None, :], (m, NPAIR, K)).ravel()
    urow = np.arange(nu)
    blocks = []
    for sign in (1.0, -1.0):                                   # sign (z + f.W) - u <= 0
        blocks.append(sp.csr_matrix((np.concatenate([sign * coef, -np.ones(nu)]),
                                     (np.concatenate([row, urow]), np.concatenate([wcol, nw + urow]))),
                                    shape=(nu, nw + nu + 1)))
    sums = sp.csr_matrix((np.concatenate([np.tile(MULT, m), -np.ones(m)]),
                          (np.concatenate([np.repeat(np.arange(m), NPAIR), np.arange(m)]),
                           np.concatenate([nw + urow, np.full(m, nw + nu)]))), shape=(m, nw + nu + 1))
    A = sp.vstack(blocks + [sums], format='csr')
    b = np.concatenate([-Z.ravel(), Z.ravel(), np.zeros(m)])
    cost = np.zeros(nw + nu + 1)
    cost[-1] = 1.0
    res = linprog(cost, A_ub=A, b_ub=b, bounds=[(None, None)] * nw + [(0.0, None)] * (nu + 1), method='highs')
    assert res.status == 0, res.message
    return float(res.x[-1]), res.x[:nw].reshape(K, NPAIR)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--result', required=True, help='result (or .partial) of the run that made the samples')
    ap.add_argument('--samples', required=True)
    ap.add_argument('--basis', required=True)
    ap.add_argument('--rows', type=int, default=250, help='size of the subset')
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    with open(args.result) as f:
        other = json.load(f)
    with open(args.basis) as f:
        basis = json.load(f)
    a = np.fromfile(args.samples).reshape(-1, 1 + K * K + K * NPAIR)
    T, n = other['years'], len(a)
    assert abs(abs(a[-1, 0]) - T) < 1e-6 * T, 'the samples do not reach the end of the run'
    assert basis['direction'] == other['direction'] and basis['years'] == T
    M = cv.frame_change(other['basis_integers'], basis['integers'])
    Fs = a[:, 1:1 + K * K].reshape(-1, K, K) @ M
    Zs = np.concatenate([cv.pairs_change(a[i:i + 500, 1 + K * K:].reshape(-1, K, NPAIR), M)
                         for i in range(0, n, 500)])
    del a
    W, Hls, Hfit = cv.fit_tensor(Fs, Zs)
    S = cv.row_sums(Zs + Fs @ W)
    seen, sel = set(), []
    for idx in np.argsort(S, axis=None)[::-1]:
        k, r = divmod(int(idx), K)
        if (k // 4, r) not in seen:
            seen.add((k // 4, r))
            sel.append((k, r))
            if len(sel) == args.rows:
                break
    ks, rs = np.array(sel).T
    t0 = time.time()
    bound, Wlp = subset_minimum(Fs[ks, rs], Zs[ks, rs])
    secs = time.time() - t0
    check = float(cv.row_sums(Zs[ks, rs] + np.einsum('ij,jp->ip', Fs[ks, rs], Wlp)).max())
    rec = {'model': other['model'], 'log10_years': other['log10_years'], 'years': T,
           'direction': other['direction'], 'basis': os.path.basename(args.basis), 'samples': n,
           'fit_sampled_H_least_squares': float(Hls), 'fit_sampled_H': float(Hfit),
           'subset_rows': len(sel), 'subset_smallest_sum_under_fit': float(S[ks[-1], rs[-1]]),
           'lower_bound_any_tensor': bound, 'subset_max_of_lp_tensor': check,
           'fit_over_bound': float(Hfit / bound), 'lp_seconds': secs}
    print('%s: fit sampled H %.4f (least squares %.4f); no tensor is below %.4f on these samples (%d rows, %.0fs); '
          'ratio %.4f' % (rec['basis'], Hfit, Hls, bound, len(sel), secs, Hfit / bound), flush=True)
    assert abs(check - bound) < 1e-6 * bound, 'the LP tensor does not attain the LP value on the subset'
    if args.out:
        with open(args.out, 'w') as f:
            json.dump(rec, f, indent=1)


if __name__ == '__main__':
    main()
