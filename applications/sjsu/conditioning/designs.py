#!/usr/bin/env python3
"""Compare the measured frame, inverse and chart norms with the quadratic designs.

The four designs and their scalar test are those of native/quadratic/budget.py, which mirrors
SJSUFull/LongQuadratic. The staged designs take their caps from native/quadratic/stages.py.
This script only substitutes measured numbers for the caps. It checks no trajectory and proves
nothing.

For each result it prints
  the window of scalar rescalings F -> sF, Z -> s^2 Z that fits the caps of the design,
  the largest H the caps would allow for the measured B and C,
  the largest physical radius the same scalar test admits when the measured norms, with a
  stated safety factor, replace the caps (residual bounds of the design unchanged). This
  column is left empty for the staged designs, whose test has several stages.
Bases whose column lengths adjust.py changed (results/adjusted_*.json) get rows of their own.

`--sensitivity` adds, for the designs with a single scalar test, how that largest radius responds
to each norm: the change of its logarithm per unit change of log B, log C and log H, from the
radius at the norm raised and lowered by 5%.

Usage: python3 designs.py [--results results] [--budget ../native/quadratic/budget.py] [--safety 1.02]
"""
import argparse
import glob
import importlib.util
import json
import math
import os
import sys
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
NAME = {1: 'forward', -1: 'backward'}
CASES = {7: ['10', '10staged'], 8: ['100', '100staged'], 9: ['1000', '1000staged', 'broad']}


def load_budget(path):
    """budget.py, and stages.py beside it when present."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(path)))
    spec = importlib.util.spec_from_file_location('budget', path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules['budget'] = mod
    spec.loader.exec_module(mod)
    try:
        import stages
    except ImportError:
        stages = None
    return mod, stages


def rational(x, digits=6):
    """A rational slightly above the float x."""
    e = digits - 1 - int(math.floor(math.log10(x)))
    return Q(math.ceil(x * 10 ** e), 10 ** e) if e >= 0 else Q(math.ceil(x / 10 ** -e) * 10 ** -e)


def largest_radius(budget, case, B, C, H):
    """Largest radius passing budget.compute with caps replaced by B, C (proposed inverse), H."""
    p = budget.settings(case)
    peak = int(math.ceil(C))
    err = Q(1, 2 ** 12) + Q(18 * peak, 2 ** 60)
    inv = Q(peak) / (1 - err) * Q(1000001, 1000000)          # a bound for the true inverse
    p = p | dict(frame=rational(B), peak=peak, inverse=inv, bend=rational(H))
    c, h = float(inv), float(p['bend'])

    def best_for_cap(r):
        """For the cap r of the normalized radius: largest start, then the radius entry allows."""
        q = p | dict(cap=Q(r).limit_denominator(10 ** 40), start=Q(r).limit_denominator(10 ** 40) / 2,
                     radius=Q(1, 10 ** 60))
        res = budget.compute(**q)
        t = res['tests']
        if not (t['inverse'] and t['vertex'] and t['position'] and t['contraction']):
            return None
        rate = float(res['rate'])
        start = r - float(sum(res['cost'].values())) / (1 - rate)
        if start <= 0:
            return None
        return start / c - h * start * start - 2.0 ** -160, start

    best = None
    lo, hi = -40.0, -2.0
    for _ in range(4):                                         # nested scans of log10 r
        grid = [lo + (hi - lo) * i / 200 for i in range(201)]
        vals = [(best_for_cap(10 ** g), g) for g in grid]
        vals = [(v[0], v[1], g) for v, g in vals if v is not None and v[0] > 0]
        if not vals:
            return None
        rad, start, g = max(vals)
        best = (rad, start, 10 ** g)
        step = (hi - lo) / 200
        lo, hi = g - 2 * step, g + 2 * step
    rad, start, cap = best
    # confirm with exact arithmetic at values rounded inward
    q = p | dict(radius=Q(math.floor(rad * 0.999 * 10 ** 40), 10 ** 40),
                 start=Q(math.floor(start * 0.9995 * 10 ** 40), 10 ** 40),
                 cap=Q(math.ceil(cap * 10 ** 40), 10 ** 40))
    res = budget.compute(**q)
    return dict(radius=float(q['radius']), start=float(q['start']), cap=float(q['cap']),
                passed=all(res['tests'].values()), used=float(res['used']), rate=float(res['rate']))


def sensitivity(budget, case, B, C, H, step=1.05):
    """d log(largest radius) / d log of B, C and H, by central differences."""
    out = []
    for i in range(3):
        up, down = [B, C, H], [B, C, H]
        up[i] *= step
        down[i] /= step
        r = [largest_radius(budget, case, *v) for v in (up, down)]
        out.append(None if None in r else math.log(r[0]['radius'] / r[1]['radius']) / (2 * math.log(step)))
    return out


def sci(x, digits=1):
    m, e = ('%.*e' % (digits, x)).split('e')
    return '$%s\\cdot10^{%d}$' % (m, int(e))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--results', default=os.path.join(HERE, 'results'))
    ap.add_argument('--budget', default=os.path.join(HERE, '..', 'native', 'quadratic', 'budget.py'))
    ap.add_argument('--safety', type=float, default=1.02, help='factor applied to measured B, C and H')
    ap.add_argument('--assume-ratio', type=float, default=None,
                    help='where no chart was measured, assume H = ratio * B^2')
    ap.add_argument('--sensitivity', action='store_true',
                    help='also print how the largest radius responds to B, C and H')
    args = ap.parse_args()
    budget, stages = load_budget(args.budget)
    load = lambda pat: [json.load(open(f)) for f in sorted(glob.glob(os.path.join(args.results, pat)))]
    key = lambda rows: tuple(int(x) for row in rows for x in row)       # a chart belongs to one basis
    curv = {key(d['basis_integers']): d['rounds'][-1]['H'] for d in load('curvature_*.json')}
    bases = sorted(load('basis_*.json') + load('adjusted_*.json'),
                   key=lambda d: (d['log10_years'], -d['direction'], 'adjusted' in d))
    print('Measured norms against the designs of native/quadratic (safety factor %.2f in the radius column)\n'
          % args.safety)
    print('| Years | Direction | $B$ | $C/T$ | $H$ | Design | Caps $B$, $C/T$, $H$ | Scale window | Largest $H$ the caps allow '
          '| Fits | Design radius | Largest radius, same test |')
    print('|---|---|---:|---:|---:|---|---|---|---:|---|---:|---:|')
    sens = []
    for d in bases:
        k = d['log10_years']
        checks = d['checks'] + d.get('checks_unfinished', [])   # an interrupted check covers part of the run
        if k not in CASES or not checks:
            continue
        fine = [c for c in checks if c['h'] <= 0.5]            # every step, accurate flows only
        B, C = max(c['B'] for c in fine), max(c['C'] for c in fine)
        H = curv.get(key(d['integers']))
        assumed = H is None and args.assume_ratio is not None
        if assumed:
            H = args.assume_ratio * B * B
        for case in CASES[k]:
            staged = case.endswith('staged')
            if staged and stages is None:
                continue
            p = stages.settings(case)[2] if staged else budget.settings(case)
            lo, hi = Q(rational(C)) / Q(p['peak']), p['frame'] / rational(B)
            hmax = float(p['bend']) / float(lo) ** 2
            cells = ['$10^{%d}$' % k, NAME[d['direction']] + (', adjusted' if 'adjusted' in d else '')
                     + ('' if d['checks'] else ' (part of the run)'),
                     '%.3f' % B, '%.3f' % (C / d['years']),
                     ('%.3f%s' % (H, ' (assumed)' if assumed else '')) if H else 'not measured', '`%s`' % case,
                     '%g, %g, %g' % (float(p['frame']), p['peak'] / d['years'], float(p['bend'])),
                     '%.3f to %.3f' % (float(lo), float(hi)) if lo <= hi else 'empty', '%.2f' % hmax]
            if H:
                top = min(float(hi), math.sqrt(float(p['bend']) / H))
                cells.append('yes' if float(lo) <= top else 'no')
                best = None if staged else largest_radius(budget, case, args.safety * B, args.safety * C, args.safety * H)
                cells += [sci(float(p['radius']), 0),
                          '' if staged else (sci(best['radius']) + ('' if best['passed'] else ' (not confirmed)')) if best else 'none']
                if args.sensitivity and best and not staged and not assumed:
                    e = sensitivity(budget, case, args.safety * B, args.safety * C, args.safety * H)
                    sens.append(cells[:2] + ['`%s`' % case, '%.3g' % best['radius']]
                                + ['none' if x is None else '%.2f' % x for x in e])
            else:
                cells += ['open' if lo <= hi else 'no', sci(float(p['radius']), 0), '']
            print('| ' + ' | '.join(cells) + ' |')
    if sens:
        print('\nResponse of the largest radius to each norm: change of log radius per unit of log norm\n')
        print('| Years | Direction | Design | Largest radius | to $B$ | to $C$ | to $H$ |')
        print('|---|---|---|---:|---:|---:|---:|')
        for row in sens:
            print('| ' + ' | '.join(row) + ' |')


if __name__ == '__main__':
    main()
