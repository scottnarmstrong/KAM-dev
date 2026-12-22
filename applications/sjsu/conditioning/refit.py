#!/usr/bin/env python3
"""The fitted quadratic chart of another basis, read from the kept samples of a first chart pass.

Nothing is integrated. The samples of the first pass of curvature.py are rewritten in the new
frame (curvature.frame_change and curvature.pairs_change), the tensor is fitted there with
curvature.fit_tensor, and the row sums of the fitted chart are read at the sample dates.

The result is a sampled value. A pass at every step gives a few per cent more (see the sampled
and every-step columns of tables.py). The samples file is the `.samples.bin` of a first pass,
kept by a hard link made while the pass runs, because curvature.py deletes it afterwards.

Usage:
    python3 refit.py --result CURVATURE.json --samples first_pass_samples.bin \
        --basis results/basis_fwd_1e8.json --basis results/adjusted_fwd_1e8.json --out FILE
"""
import argparse
import json
import os

import numpy as np

import curvature as cv

K, NPAIR = cv.K, cv.NPAIR


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--result', required=True, help='result (or .partial) of the run that made the samples')
    ap.add_argument('--samples', required=True)
    ap.add_argument('--basis', required=True, action='append', help='basis file; may be repeated')
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    with open(args.result) as f:
        other = json.load(f)
    a = np.fromfile(args.samples).reshape(-1, 1 + K * K + K * NPAIR)
    T, n = other['years'], len(a)
    assert abs(abs(a[-1, 0]) - T) < 1e-6 * T, 'the samples do not reach the end of the run'
    res = {'model': other['model'], 'log10_years': other['log10_years'], 'years': T,
           'direction': other['direction'], 'samples_of': other['basis'], 'samples': n,
           'scheme': other['scheme'], 'h': other['h'], 'bases': []}
    for bfile in args.basis:
        with open(bfile) as f:
            basis = json.load(f)
        assert basis['direction'] == other['direction'] and basis['years'] == T
        M = cv.frame_change(other['basis_integers'], basis['integers'])
        Fs = a[:, 1:1 + K * K].reshape(-1, K, K) @ M
        Zs = np.concatenate([cv.pairs_change(a[i:i + 500, 1 + K * K:].reshape(-1, K, NPAIR), M)
                             for i in range(0, n, 500)])
        s0 = cv.row_sums(Zs).max(axis=1)
        W, Hls, Hfit = cv.fit_tensor(Fs, Zs)
        s1 = cv.row_sums(Zs + Fs @ W).max(axis=1)
        tenth = lambda s: [float(s[i * (n - 1) // 10:(i + 1) * (n - 1) // 10 + 1].max()) for i in range(10)]
        rec = {'basis': os.path.basename(bfile),
               'same_frame_as_samples': bool(np.allclose(M, np.eye(K), atol=1e-12)),
               'sampled_B': float(np.abs(Fs).sum(axis=2).max()),
               'first_pass_sampled_H': float(s0.max()),
               'fit_sampled_H_least_squares': float(Hls),
               'fit_sampled_H': float(Hfit),
               'fit_sampled_H_at_years': float(a[int(s1.argmax()), 0]),
               'fit_sampled_H_by_tenth_of_run': tenth(s1)}
        res['bases'].append(rec)
        print('%s: sampled B %.4f, first pass sampled H %.4f -> fit sampled H %.4f (least squares %.4f)' % (
            rec['basis'], rec['sampled_B'], rec['first_pass_sampled_H'], Hfit, Hls))
        print('   by tenth of the run: ' + ' '.join('%.3f' % x for x in rec['fit_sampled_H_by_tenth_of_run']),
              flush=True)
        del Fs, Zs
    if args.out:
        with open(args.out, 'w') as f:
            json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
