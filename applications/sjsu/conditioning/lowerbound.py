#!/usr/bin/env python3
"""A lower bound for B C that holds for every initial frame.

For any frame, B C >= ||F(t)|| ||F(s)^{-1}|| >= ||F(t) F(s)^{-1}|| = ||D phi_t (D phi_s)^{-1}|| for all
times s, t of the run. The right side does not depend on the frame. The script evaluates it on a grid
of pairs of stored samples of one pass (the file PREFIX.samples.bin of sjsu_tangent, whose records are
equally spaced in time and start at t = 0) and prints the largest value.

Usage: python3 lowerbound.py --samples PREFIX.samples.bin --years T [--grid 2001] [--out FILE.json]
"""
import argparse
import json

import numpy as np

K = 12


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--samples', required=True)
    ap.add_argument('--years', type=float, required=True, help='time of the last stored sample')
    ap.add_argument('--grid', type=int, default=2001)
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    a = np.memmap(args.samples, dtype=np.float64, mode='r').reshape(-1, 2, K, K)
    n = len(a)
    idx = np.unique(np.round(np.linspace(0, n - 1, min(args.grid, n))).astype(int))
    F = np.array(a[idx, 0])
    G = np.array(a[idx, 1])
    t = args.years * idx / (n - 1)
    best, arg = 0.0, (0, 0)
    for i in range(len(idx)):
        norms = np.abs(F[i] @ G).sum(axis=2).max(axis=1)       # ||F(t_i) G(s_j)|| for all j
        j = int(norms.argmax())
        if norms[j] > best:
            best, arg = float(norms[j]), (i, j)
    res = {'samples': n, 'grid': len(idx), 'years': args.years,
           'max_norm': best, 'max_norm_over_T': best / abs(args.years),
           't_at_max': float(t[arg[0]]), 's_at_max': float(t[arg[1]]),
           'flow_derivative_norm_at_end': float(np.abs(F[-1] @ G[0]).sum(axis=1).max())}
    print('grid %d of %d samples: max ||D phi_t (D phi_s)^-1|| = %.5g at t = %.4g, s = %.4g;  no frame has'
          ' B C / T below %.2f' % (len(idx), n, best, res['t_at_max'], res['s_at_max'], res['max_norm_over_T']))
    if args.out:
        with open(args.out, 'w') as f:
            json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
