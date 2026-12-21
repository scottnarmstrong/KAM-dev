#!/usr/bin/env python3
"""Tables from ladder results: frame caps, element windows, and the uniform comparison.

The caps and windows are those of `SJSURational.UniformTests` and `SJSURational.Long.windows` in
`applications/sjsu/validated`: frame norm at most 6, inverse norm at most `cap`, and at every
vertex a_J in [5.181, 5.229], e_J <= 0.066, a_S in [9.451, 9.649], e_S <= 0.094,
a_U in [19.001, 19.429], e_U <= 0.074.

Usage: python3 summarize.py results/*.json
"""
import json
import sys

WINDOWS = ((5.181, 5.229, 0.066), (9.451, 9.649, 0.094), (19.001, 19.429, 0.074))
CAP_PER_YEAR = 11.0        # inverse cap 1.1e8 at 1e7 yr and 1.1e10 at 1e9 yr, with frame norm 6
H = 0.25


def leading_term(bc, years):
    """Quadratic term of the note's comparison sum per unit physical radius:
    N C h/(1-h^2) ((1+h) B/(1-h^2))^2 C = N h (1+h)^2/(1-h^2)^3 (B C)^2 with N = 4 T."""
    n = 4.0 * years
    return n * H * (1 + H) ** 2 / (1 - H * H) ** 3 * bc * bc


def main():
    rows = []
    for path in sys.argv[1:]:
        with open(path) as f:
            for r in json.load(f)['decades']:
                rows.append(r)
    rows.sort(key=lambda r: (r['log10_years'], -r['direction'], -r['h']))
    print('| Years | Direction | Step (yr) | B | C | B·C/T | C at B = 6 | 11 T (the Lean cap on C at 10^7 and 10^9) | Largest radius at ratio 0.9 |')
    print('|---|---|---:|---:|---:|---:|---:|---:|---:|')
    for r in rows:
        T = r['years']
        bc = r['B'] * r['C']
        rho = 0.9 / leading_term(bc, T)
        print('| 10^%d | %s | %g | %.3f | %.3e | %.1f | %.3e | %.1e | %.1e |'
              % (r['log10_years'], 'forward' if r['direction'] > 0 else 'backward', r['h'], r['B'], r['C'],
                 bc / T, bc / 6, CAP_PER_YEAR * T, rho))
    print()
    print('| Years | Direction | Step (yr) | a_J | e_J max | a_S | e_S max | a_U | e_U max | inside windows | min Sun distance | min pair distances |')
    print('|---|---|---:|---|---:|---|---:|---|---:|---|---:|---|')
    for r in rows:
        p = r['planets']
        ok = all(WINDOWS[i][0] <= p[i][0] and p[i][1] <= WINDOWS[i][1] and p[i][3] <= WINDOWS[i][2] for i in range(3))
        print('| 10^%d | %s | %g | [%.4f, %.4f] | %.4f | [%.4f, %.4f] | %.4f | [%.3f, %.3f] | %.4f | %s | %.4f | %.3f, %.3f, %.3f |'
              % (r['log10_years'], 'forward' if r['direction'] > 0 else 'backward', r['h'],
                 p[0][0], p[0][1], p[0][3], p[1][0], p[1][1], p[1][3], p[2][0], p[2][1], p[2][3],
                 'yes' if ok else 'NO', min(x[4] for x in p), *r['pair_min']))
    print()
    print('| Years | Direction | Step (yr) | row-sum norm of the flow derivative at the end, per year | max defect of G F - I | max relative energy error |')
    print('|---|---|---:|---:|---:|---:|')
    for r in rows:
        print('| 10^%d | %s | %g | %.3f | %.1e | %.1e |'
              % (r['log10_years'], 'forward' if r['direction'] > 0 else 'backward', r['h'],
                 r['flow_derivative_rownorm_at_end'] / r['years'], r['defect'], r['dE_max']))


if __name__ == '__main__':
    main()
