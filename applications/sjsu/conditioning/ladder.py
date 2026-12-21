#!/usr/bin/env python3
"""Conditioning of one transported frame over successive decades of time (planar Table 1 orbit).

For each horizon T = 10^3, 10^4, ... the script

  1. runs a pilot pass with the frame fitted at the previous horizon and samples F(t), F(t)^{-1};
  2. refits one initial frame to the sampled history (the recipe of the research note, optionally
     followed by a local search on the sampled product B C);
  3. runs a second pass with the fitted frame and records, over EVERY step of the pass, the
     largest row-sum norm of the transported frame (B) and of its inverse (C).

The second pass also records the element ranges and the minimum distances. All of this is
binary64 arithmetic with a symplectic splitting method. It tests whether the uniform frame caps
assumed for the longer horizons are plausible. It proves nothing.

Usage: python3 ladder.py --work DIR --out results.json [--h 0.5] [--scheme 4] [--dir 1]
                            [--kmin 3] [--kmax 9] [--search] [--resume results.json] [--a-uranus A]
"""
import argparse
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pilot  # noqa: E402


def product(M, Minv, Fs, Gs):
    return pilot.rownorm(Fs @ M).max() * pilot.rownorm(Minv @ Gs).max()


def equalise(M, Minv, Gs):
    d = np.abs(Minv @ Gs).sum(axis=2).max(axis=0)
    return M * d[None, :], Minv / d[:, None]


def local_search(M, Minv, Fs, Gs, sweeps=6, verbose=False):
    """Coordinate search over elementary column operations M -> M (I + a e_j e_i^T), each followed
    by the optimal column scaling. Decreases the sampled product B C monotonically."""
    K = M.shape[0]
    M, Minv = equalise(M, Minv, Gs)
    best = product(M, Minv, Fs, Gs)
    for sweep in range(sweeps):
        start = best
        for i in range(K):
            for j in range(K):
                if i == j:
                    continue
                # column i of M receives a * column j; scale a by the relative column sizes
                scale = np.abs(Fs @ M[:, i]).max() / np.abs(Fs @ M[:, j]).max()
                for a0 in (0.3, 0.1, 0.03, 0.01):
                    improved = True
                    while improved:
                        improved = False
                        for sgn in (1.0, -1.0):
                            a = sgn * a0 * scale
                            M2 = M.copy(); M2[:, i] += a * M[:, j]
                            Mi2 = Minv.copy(); Mi2[j, :] -= a * Minv[i, :]
                            M2, Mi2 = equalise(M2, Mi2, Gs)
                            val = product(M2, Mi2, Fs, Gs)
                            if val < best * (1 - 1e-4):
                                M, Minv, best, improved = M2, Mi2, val, True
                                break
        if verbose:
            print('    search sweep %d: sampled B*C %.6g -> %.6g' % (sweep, start, best), flush=True)
        if best > start * (1 - 2e-3):
            break
    B = pilot.rownorm(Fs @ M).max()
    return M / B, Minv * B, best


def one_pass(args, tag, T, F0, kappa, c, q, w):
    nsteps = int(round(T / args.h))
    nblocks = min(nsteps, args.blocks)
    spb = nsteps // nblocks
    assert spb * nblocks == nsteps
    t0 = time.time()
    prefix = pilot.run(args.work, tag, 2, args.scheme, args.dir * args.h, nblocks, spb, kappa, c, q, w,
                       F0_phys=F0)
    return prefix, time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--work', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--h', type=float, default=0.5)
    ap.add_argument('--scheme', type=int, default=4)
    ap.add_argument('--dir', type=int, default=1)
    ap.add_argument('--kmin', type=int, default=3)
    ap.add_argument('--kmax', type=int, default=9)
    ap.add_argument('--blocks', type=int, default=20000)
    ap.add_argument('--search', action='store_true')
    ap.add_argument('--resume', default=None, help='results file whose last frame seeds the first pilot')
    ap.add_argument('--a-uranus', default=None, help='replace the Table 1 semimajor axis of Uranus (control runs)')
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    model = 'planar SLG Table 1, Poincare reading'
    if args.a_uranus:
        a = list(pilot.TABLE1['a']); a[2] = args.a_uranus; pilot.TABLE1['a'] = tuple(a)
        model += ', semimajor axis of Uranus replaced by ' + args.a_uranus
    kappa, c, q, w = pilot.planar_center()
    K = 12
    name = 'h%g_s%d_%s' % (args.h, args.scheme, 'fwd' if args.dir > 0 else 'bwd')
    records = []
    F0 = np.eye(K)
    if args.resume:
        with open(args.resume) as f:
            old = json.load(f)
        records = [r for r in old['decades'] if r['log10_years'] < args.kmin]
        F0 = np.array(records[-1]['frame'])
    for k in range(args.kmin, args.kmax + 1):
        T = 10.0 ** k
        # pilot pass
        pre, secs1 = one_pass(args, '%s_T%d_pilot' % (name, k), T, F0, kappa, c, q, w)
        Fs, Gs = pilot.read_samples(pre, K)
        sp = pilot.read_summary(pre)
        M, Minv, Bs, Cs = pilot.fit_frame(Fs, Gs)
        fit_product = Bs * Cs
        if args.search:
            sub = max(1, len(Fs) // 2000)
            M, Minv, _ = local_search(M, Minv, Fs[::sub], Gs[::sub], verbose=True)
            Bs, Cs = pilot.rownorm(Fs @ M).max(), pilot.rownorm(Minv @ Gs).max()
        F1 = F0 @ M
        F1 = F1 / np.abs(F1).sum(axis=1).max()            # ||F(0)|| = 1; the product B C is scale free
        os.remove(pre + '.samples.bin')
        # second pass with the fitted frame: maxima over every step
        pre2, secs2 = one_pass(args, '%s_T%d_check' % (name, k), T, F1, kappa, c, q, w)
        s = pilot.read_summary(pre2)
        blocks = pilot.read_blocks(pre2)
        F2s, G2s = pilot.read_samples(pre2, K)
        _, bound = pilot.rescale(s['Fmax'], s['Growmax'])
        G0 = G2s[0]
        phi_end = s['Fend'] @ G0
        rec = {
            'log10_years': k, 'years': T, 'direction': args.dir, 'h': args.h, 'scheme': args.scheme,
            'steps': int(s['steps']),
            'pilot': {'B': sp['B'], 'C': sp['C'], 'defect': sp['defect'], 'seconds': secs1},
            'fit_sampled_product_over_T': fit_product / T,
            'sampled_product_over_T': Bs * Cs / T,
            'B': s['B'], 'C': s['C'], 'BC_over_T': s['B'] * s['C'] / T,
            'BC_over_T_sampled_only': pilot.rownorm(F2s).max() * pilot.rownorm(G2s).max() / T,
            'BC_over_T_after_rescaling_bound': bound / T,
            'C_at_B6': s['B'] * s['C'] / 6.0,
            'flow_derivative_rownorm_at_end': float(np.abs(phi_end).sum(axis=1).max()),
            'defect': s['defect'], 'dE_max': s['dE'], 'dL_end': float(blocks[-1, -2]),
            'planets': s['planet'].tolist(), 'pair_min': s['pairs'].tolist(),
            'kepler_fail': s['kepler_fail'], 'seconds': secs2,
            'frame': F1.tolist(),
        }
        records.append(rec)
        print('T=1e%d %s h=%g: B %.4f C %.5g  BC/T %.2f (sampled %.2f, rescale bound %.2f)  |Phi(T)| %.5g'
              '  defect %.1e dE %.1e  [%.0fs + %.0fs]'
              % (k, 'fwd' if args.dir > 0 else 'bwd', args.h, s['B'], s['C'], rec['BC_over_T'],
                 rec['BC_over_T_sampled_only'], rec['BC_over_T_after_rescaling_bound'],
                 rec['flow_derivative_rownorm_at_end'], s['defect'], s['dE'], secs1, secs2), flush=True)
        os.remove(pre2 + '.samples.bin')
        with open(args.out, 'w') as f:
            json.dump({'model': model, 'decades': records}, f, indent=1)
        F0 = F1


if __name__ == '__main__':
    main()
