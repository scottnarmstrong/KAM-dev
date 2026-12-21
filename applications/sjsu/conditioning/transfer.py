#!/usr/bin/env python3
"""How accurately must the pilot follow the flow before its fitted frame can be reused?

Take the frame fitted at horizon 10^k by a ladder run at one step size and transport it with a
different step size (a stand-in for a more accurate flow). Report the per-step maxima B and C of
that pass next to the values of the original run. A frame that is only adapted to the pilot's own
slightly different dynamics loses its bound on B in proportion to the horizon.

Usage: python3 transfer.py --work DIR --frames ladder.json --k 7 --h 0.25 [--scheme 4]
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
    ap.add_argument('--h', type=float, required=True)
    ap.add_argument('--scheme', type=int, default=4)
    ap.add_argument('--blocks', type=int, default=2000)
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    with open(args.frames) as f:
        recs = json.load(f)['decades']
    rec = [r for r in recs if r['log10_years'] == args.k][0]
    kappa, c, q, w = pilot.planar_center()
    T = rec['years']
    nsteps = int(round(T / args.h))
    nblocks = min(nsteps, args.blocks)
    tag = 'transfer_k%d_from%g_to%g_s%d_%s' % (args.k, rec['h'], args.h, args.scheme, 'f' if rec['direction'] > 0 else 'b')
    pre = pilot.run(args.work, tag, 2, args.scheme, rec['direction'] * args.h, nblocks, nsteps // nblocks,
                    kappa, c, q, w, F0_phys=np.array(rec['frame']), sample_every=0)
    s = pilot.read_summary(pre)
    out = {'log10_years': args.k, 'direction': rec['direction'], 'frame_h': rec['h'], 'frame_scheme': rec['scheme'],
           'flow_h': args.h, 'flow_scheme': args.scheme,
           'B_native': rec['B'], 'C_native': rec['C'], 'B': s['B'], 'C': s['C'],
           'B_ratio': s['B'] / rec['B'], 'C_ratio': s['C'] / rec['C'],
           'BC_over_T_native': rec['BC_over_T'], 'BC_over_T': s['B'] * s['C'] / T}
    print(json.dumps(out))
    if args.out:
        with open(args.out, 'a') as f:
            f.write(json.dumps(out) + '\n')


if __name__ == '__main__':
    main()
