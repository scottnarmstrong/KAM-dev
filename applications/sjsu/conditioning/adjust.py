#!/usr/bin/env python3
"""Adjust the column lengths of a tested basis so that every row of the inverse peaks at the same value.

A binary64 experiment. Nothing here is validated arithmetic or a Lean claim.

Multiply column j of the epoch frame by d_j. Then F(t) becomes F(t) diag(d) and row j of the inverse
is divided by d_j at every date, so its maximum over every step, U_j, becomes U_j / d_j exactly. B
increases with every d_j. For fixed column directions the product BC is therefore smallest when d_j
is proportional to U_j (`pilot.rescale`). SJSU HQ's `native/checkpoints/rebalance.py` applies the
same rule to its gap monitor. A fit on samples cannot do this, because the samples miss the peaks of
the inverse rows by different amounts.

The factors are normalised to geometric mean 1. The new C is then the geometric mean of the U_j. The
new B is not known from the old run; test the output at every step:

  python3 adjust.py --basis results/basis_fwd_1e9.json --out DIR/adjusted_fwd_1e9.json
  python3 basis.py --work DIR --seed results/fwd_h1.json --k 9 --out DIR/adjusted_fwd_1e9.json

U_j is the largest value over the finished checks on the pilot's scheme with a step no longer than
the pilot's.
"""
import argparse
import json
import os
from fractions import Fraction

import numpy as np

K = 12


def factors(d):
    """Row maxima of the inverse over the fine checks, the factors, and the new C."""
    ps, ph = d['pilot']['scheme'], d['pilot']['h']
    use = [c for c in d['checks'] if c['scheme'] == ps and c['h'] <= ph and 'inverse_row_max' in c]
    if not use:
        raise SystemExit('no finished check with inverse row maxima on the pilot scheme')
    U = np.max([c['inverse_row_max'] for c in use], axis=0)
    cnew = float(np.exp(np.log(U).mean()))
    return U, U / cnew, cnew, use


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--basis', required=True)
    ap.add_argument('--out', required=True)
    args = ap.parse_args()
    with open(args.basis) as f:
        d = json.load(f)
    U, fac, cnew, use = factors(d)
    old = d['integers']
    new = [[int(round(Fraction(old[i][j]) * Fraction(float(fac[j])))) for j in range(K)] for i in range(K)]
    flip = [1] * (K // 2) + [-1 if d['direction'] < 0 else 1] * (K // 2)
    Bold = max(c['B'] for c in use)
    Cold = float(U.max())
    out = {k: d[k] for k in ('model', 'log10_years', 'years', 'direction', 'seed', 'pilot', 'fit')}
    out['adjusted'] = {
        'from': os.path.basename(args.basis),
        'rule': 'column j times U_j / geometric mean of U, U_j the every-step maximum of row j of the inverse',
        'flows_used': [{'scheme': c['scheme'], 'h': c['h']} for c in use],
        'inverse_row_max_before': U.tolist(), 'factors': fac.tolist(),
        'B_before': Bold, 'C_before': Cold, 'BC_over_T_before': Bold * Cold / d['years'],
        'C_expected': cnew,
    }
    out['integers'] = new
    out['integers_checkpoint_convention'] = [[new[i][j] * flip[i] for j in range(K)] for i in range(K)]
    out['checks'] = []
    with open(args.out, 'w') as f:
        json.dump(out, f, indent=1)
    print('%s: C/T %.4f -> %.4f, factors %.3f to %.3f; BC/T %.2f -> %.2f if B stayed at %.4f' % (
        os.path.basename(args.basis), Cold / d['years'], cnew / d['years'], fac.min(), fac.max(),
        Bold * Cold / d['years'], Bold * cnew / d['years'], Bold))


if __name__ == '__main__':
    main()
