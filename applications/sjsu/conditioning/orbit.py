#!/usr/bin/env python3
"""Orbit-only run of the planar Table 1 centre, without a frame.

Stores the state every `--every` years in TAG.states.bin (input of resonance.py) and the extremes of
the osculating elements and of the distances over EVERY step in TAG.summary.txt. A billion years at
a one-year step with a state every 500 years takes about 15 minutes and 208 MB.

Usage: python3 orbit.py --work DIR --tag orbit_fwd_h1 --years 1e9 [--h 1] [--every 500] [--dir 1]
                        [--scheme 4] [--a-uranus A]
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pilot  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--work', required=True)
    ap.add_argument('--tag', required=True)
    ap.add_argument('--years', type=float, required=True)
    ap.add_argument('--h', type=float, default=1.0)
    ap.add_argument('--every', type=float, default=500.0, help='years between stored states')
    ap.add_argument('--dir', type=int, default=1)
    ap.add_argument('--scheme', type=int, default=4)
    ap.add_argument('--a-uranus', default=None, help='replace the Table 1 semimajor axis of Uranus (control runs)')
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    if args.a_uranus:
        a = list(pilot.TABLE1['a']); a[2] = args.a_uranus; pilot.TABLE1['a'] = tuple(a)
    kappa, c, q, w = pilot.planar_center()
    spb = int(round(args.every / args.h))
    nblocks = int(round(args.years / (spb * args.h)))
    os.environ['SJSU_NO_BLOCKS'] = '1'          # the per-block text file is not needed here
    pre = pilot.run(args.work, args.tag, 2, args.scheme, args.dir * args.h, nblocks, spb, kappa, c, q, w)
    with open(pre + '.summary.txt') as f:
        print(f.read())


if __name__ == '__main__':
    main()
