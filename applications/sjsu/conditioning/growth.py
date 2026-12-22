#!/usr/bin/env python3
"""Size of the flow derivative along the orbit, independent of any frame.

Transports the frame stored for horizon 10^k in a ladder result and samples
||D phi_t|| = ||F(t) F(0)^{-1}|| and ||(D phi_t)^{-1}|| = ||F(0) F(t)^{-1}|| (maximum absolute
row sum, physical coordinates) at equally spaced times. For motion on an invariant torus both
grow linearly, so the ratios to t stay in a fixed band.

Usage: python3 growth.py --work DIR --frames ladder.json --k 8 --out growth.csv [--samples 20000]
"""
import argparse
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pilot  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--work', required=True)
    ap.add_argument('--frames', required=True)
    ap.add_argument('--k', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--samples', type=int, default=20000)
    ap.add_argument('--a-uranus', default=None, help='replace the Table 1 semimajor axis of Uranus (control runs)')
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    if args.a_uranus:
        a = list(pilot.TABLE1['a']); a[2] = args.a_uranus; pilot.TABLE1['a'] = tuple(a)
    with open(args.frames) as f:
        rec = [r for r in json.load(f)['decades'] if r['log10_years'] == args.k][0]
    kappa, c, q, w = pilot.planar_center()
    T, h = rec['years'], rec['h']
    nsteps = int(round(T / h))
    nb = min(nsteps, args.samples)
    pre = pilot.run(args.work, 'growth_k%d' % args.k, 2, rec['scheme'], rec['direction'] * h, nb, nsteps // nb,
                    kappa, c, q, w, F0_phys=np.array(rec['frame']))
    Fs, Gs = pilot.read_samples(pre, 12)
    os.remove(pre + '.samples.bin')
    t = np.arange(len(Fs)) * (T / nb)
    fwd = pilot.rownorm(Fs @ Gs[0])
    inv = pilot.rownorm(Fs[0] @ Gs)
    step = max(1, len(t) // 2000)
    np.savetxt(args.out, np.stack([t, fwd, inv], axis=1)[::step], delimiter=',',
               header='years,rownorm_flow_derivative,rownorm_inverse', comments='')
    print('| Years | min | median | max | inverse, median |')
    print('|---|---:|---:|---:|---:|')
    edges = [x for x in (1e3, 1e4, 1e5, 1e6, 2e6, 4e6, 6e6, 8e6, 1e7, 1.5e7, 2e7, 3e7, 4e7, 6e7, 8e7, 1e8,
                         2e8, 4e8, 6e8, 8e8, 1e9) if x <= T]
    for a, b in zip(edges[:-1], edges[1:]):
        m = (t >= a) & (t <= b)
        if m.sum() < 3:
            continue
        r = fwd[m] / t[m]
        print('| %.3g to %.3g | %.2f | %.2f | %.2f | %.2f |' % (a, b, r.min(), np.median(r), r.max(), np.median(inv[m] / t[m])))


if __name__ == '__main__':
    main()
