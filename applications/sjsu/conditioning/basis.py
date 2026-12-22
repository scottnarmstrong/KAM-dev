#!/usr/bin/env python3
"""Propose an epoch basis for a long horizon and test it at every step.

A binary64 experiment. Nothing here is validated arithmetic or a Lean claim.

1. Transport a seed frame with an accurate symplectic flow and sample F(t).
2. Fit a new epoch frame with `balance.fit` of `applications/sjsu/native/checkpoints`, the routine
   the checkpoint tools use. The result is rounded to multiples of 2^-60.
3. Transport the rounded frame and its exact inverse with the same flow and record the maximum
   absolute row sums B and C over every step.
4. Optionally repeat step 3 with other step sizes or schemes (`--also 864:1 4:0.25`).

The output stores the 144 integers of the frame times 2^60 in physical (q, v) coordinates, rows
first. For the backward direction `integers_checkpoint_convention` has the six velocity rows
negated, as `signed_seed` in `native/checkpoints/tools.py` expects.

Usage: python3 basis.py --work DIR --seed results/fwd_h0.5.json --k 8 --out results/basis_fwd_1e8.json
"""
import argparse
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'native', 'checkpoints'))
import pilot  # noqa: E402
import balance  # noqa: E402

K = 12


def transport(args, tag, scheme, h, T, direction, F0, kappa, c, q, w, samples):
    nsteps = int(round(T / h))
    nblocks = min(nsteps, args.blocks)
    assert nsteps % nblocks == 0
    t0 = time.time()
    pre = pilot.run(args.work, tag, 2, scheme, direction * h, nblocks, nsteps // nblocks, kappa, c, q, w,
                    F0_phys=F0, sample_every=1 if samples else 0)
    return pre, time.time() - t0


def summary(pre, T, secs, scheme, h):
    s = pilot.read_summary(pre)
    b = pilot.read_blocks(pre)
    n = len(b)
    tenths = [float(b[i * n // 10:(i + 1) * n // 10, 19].max()) for i in range(10)]
    return {'scheme': scheme, 'h': h, 'steps': int(s['steps']), 'B': s['B'], 'C': s['C'],
            'BC_over_T': s['B'] * s['C'] / T, 'defect': s['defect'], 'dE_max': s['dE'],
            'B_by_tenth_of_run': tenths, 'planets': s['planet'].tolist(), 'pair_min': s['pairs'].tolist(),
            'frame_row_max': s['Frowmax'].tolist(), 'inverse_row_max': s['Growmax'].tolist(),
            'seconds': secs}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--work', required=True)
    ap.add_argument('--seed', required=True, help='ladder results file; its frame at decade k seeds the pilot')
    ap.add_argument('--k', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--scheme', type=int, default=864)
    ap.add_argument('--h', type=float, default=0.5)
    ap.add_argument('--blocks', type=int, default=20000)
    ap.add_argument('--inverse-ratio', type=float, default=8.0, help='cap on C divided by the years')
    ap.add_argument('--cycles', type=int, default=12)
    ap.add_argument('--spacing', type=int, default=3)
    ap.add_argument('--also', nargs='*', default=[], help='further flows SCHEME:H for the rounded frame')
    ap.add_argument('--frame', default=None, help='skip steps 1 and 2 and test the frame of this basis file')
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    with open(args.seed) as f:
        rec = [r for r in json.load(f)['decades'] if r['log10_years'] == args.k][0]
    direction, T = rec['direction'], rec['years']
    side = 'fwd' if direction > 0 else 'bwd'
    kappa, c, q, w = pilot.planar_center()
    name = 'basis_%s_T%d_s%d_h%g' % (side, args.k, args.scheme, args.h)
    if os.path.exists(args.out):
        with open(args.out) as f:
            out = json.load(f)
    elif args.frame:
        with open(args.frame) as f:
            out = json.load(f)
        out['checks'] = []
    else:
        pre, secs = transport(args, name + '_pilot', args.scheme, args.h, T, direction, np.array(rec['frame']),
                              kappa, c, q, w, True)
        Fs, _ = pilot.read_samples(pre, K)
        sp = pilot.read_summary(pre)
        axes, info = balance.fit(Fs, T, args.inverse_ratio * T, args.cycles, args.spacing)
        os.remove(pre + '.samples.bin')
        flip = np.ones((K, 1), dtype=np.int64)
        if direction < 0:
            flip[K // 2:] = -1
        out = {
            'model': 'planar SLG Table 1, Poincare reading', 'log10_years': args.k, 'years': T,
            'direction': direction,
            'seed': {'file': os.path.basename(args.seed), 'h': rec['h'], 'scheme': rec['scheme']},
            'pilot': {'scheme': args.scheme, 'h': args.h, 'B': sp['B'], 'C': sp['C'], 'defect': sp['defect'],
                      'seconds': secs},
            'fit': {'routine': 'native/checkpoints/balance.py', 'samples': len(Fs),
                    'inverse_ratio': args.inverse_ratio, 'cycles': args.cycles, 'spacing': args.spacing,
                    'sampled': info['rounded']},
            'integers': axes.tolist(),
            'integers_checkpoint_convention': (axes * flip).tolist(),
            'checks': [],
        }
        with open(args.out, 'w') as f:
            json.dump(out, f, indent=1)
        print('%s 1e%d fit on %d samples: B %.4f C %.5g BC/T %.2f' % (
            side, args.k, len(Fs), info['rounded']['B'], info['rounded']['C'], info['rounded']['BC_over_T']),
            flush=True)
    F0 = np.array(out['integers'], dtype=np.float64) * 2.0 ** -60
    flows = [(args.scheme, args.h)] + [(int(a.split(':')[0]), float(a.split(':')[1])) for a in args.also]
    for scheme, h in flows:
        if any(ch['scheme'] == scheme and ch['h'] == h for ch in out['checks']):
            continue
        pre, secs = transport(args, '%s_on_s%d_h%g' % (name, scheme, h), scheme, h, T, direction, F0,
                              kappa, c, q, w, False)
        ch = summary(pre, T, secs, scheme, h)
        with open(args.out) as f:               # other flows may have been added meanwhile
            cur = json.load(f)
        cur['checks'].append(ch)
        with open(args.out, 'w') as f:
            json.dump(cur, f, indent=1)
        out = cur
        print('%s 1e%d frame on scheme %d h=%g: B %.4f C %.5g BC/T %.2f defect %.1e dE %.1e [%.0fs]' % (
            side, args.k, scheme, h, ch['B'], ch['C'], ch['BC_over_T'], ch['defect'], ch['dE_max'], secs),
            flush=True)


if __name__ == '__main__':
    main()
