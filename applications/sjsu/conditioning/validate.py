#!/usr/bin/env python3
"""Checks of the pilot against independent computations and against the validated values quoted in
docs/explorations/sjsu-full-validated-integration.md.

1. The map against an explicit Runge-Kutta solution (DOP853) of the Sun-relative equations
     q_i'' = -g(q_i) - sum_j c_j g(q_j) - sum_{j != i} c_j g(q_i - q_j),  g(x) = kappa x / |x|^3.
2. The tangent map against central differences of the map, and F^{-1} F against the identity.
3. Three eccentricities of the validated planar run, by Richardson extrapolation in h^2 for SABA4
   and directly for ABA(8,6,4) at a half-year step.
4. The second variation of `sjsu_curvature.cpp` against central differences of the tangent map.
5. With `--taylor-pilot`, the map and its derivative against the Taylor pilot of
   `applications/sjsu/native/checkpoints` (build `pilot.cpp` as its `tools.py` does).
6. With `--native`, the second variation over 32 years against the diagnostics that the quadratic
   driver of `applications/sjsu/native/tensor` saved for its example (its own frame, Z(0) = 0).

Usage: python3 validate.py --work DIR [--taylor-pilot PATH] [--native ../native] [--only-chart]
"""
import argparse
import json
import os
import subprocess
import sys

import numpy as np
from scipy.integrate import solve_ivp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pilot  # noqa: E402

TARGETS = ((+577072, 0, 'e_J', (0.0259920, 0.0259921)),
           (-17500, 1, 'e_S', (0.0853437, 0.0853438)),
           (-500000, 2, 'e_U', (0.0039403, 0.0039404)))


def chart_example(W, native):
    """Section 6. The driver's fit.py starts from its billion-year example frame with Z(0) = 0,
    reads 129 quarter-year vertices and records the largest curvature row sum, the same after a
    least-squares fit, and the frame and inverse norms after scaling the frame by 15/16. The fitted
    chart itself is stored as integers in F.txt and B.txt."""
    import curvature
    print('6. Second variation against the saved diagnostics of the quadratic driver, 32 years, ABA864')
    kappa, c, q, w = pilot.planar_center()
    Lam, _, _ = pilot.mats(c, 2)
    with open(os.path.join(native, 'tensor', 'example', 'records.json')) as f:
        saved = {d['span']['side']: d['diagnostics'] for d in json.load(f)['diagnostics']
                 if d['span']['design'] == '1000' and (d['span']['start'], d['span']['end']) == (0, 128)}
    widths = (24,) * 12 + (16,) * 144
    for side, direction in (('F', 1), ('B', -1)):
        with open(os.path.join(native, 'bench', '1000-%s.hex' % side)) as f:
            row = bytes.fromhex(f.read().splitlines()[0])
        v, i = [], 0
        for n in widths:
            v.append(int.from_bytes(row[i:i + n], 'little', signed=True))
            i += n
        F0 = np.array([float(x) for x in v[12:]]).reshape(12, 12) * 2.0 ** -96
        if side == 'B':
            F0[6:] *= -1                           # the backward table stores reversed velocity rows
        for h in (0.25, 0.125):
            n = int(round(32 / h))
            _, F, Z, _, _ = curvature.run(W, 'validate_chart', 864, direction * h, n, 1, kappa, c, q, w,
                                          np.linalg.solve(Lam, F0), np.zeros((12, 78)))
            F, Z = F[::int(round(0.25 / h))], Z[::int(round(0.25 / h))]
            fit = -np.linalg.lstsq(F.reshape(-1, 12), Z.reshape(-1, 78), rcond=None)[0]
            mine = {'unadjusted': curvature.row_sums(Z).max(), 'fitted': curvature.row_sums(Z + F @ fit).max(),
                    'frame': np.abs(F).sum(axis=-1).max() * 15 / 16,
                    'inverse': max(np.abs(np.linalg.inv(x)).sum(axis=-1).max() for x in F) * 16 / 15}
            print('   %s  h = %-5g  ' % ('forward ' if direction > 0 else 'backward', h) + '   '.join(
                '%s %.10g (%.1e)' % (name, mine[key], abs(mine[key] / saved[side][key] - 1))
                for key, name in (('unadjusted', 'H from zero'), ('fitted', 'H fitted'), ('frame', 'frame'),
                                  ('inverse', 'inverse'))))
            if h == 0.25:                          # the driver's stored chart: F(0) W scaled by (15/16)^2
                with open(os.path.join(native, 'tensor', side + '.txt')) as f:
                    stored = np.array([float(int(a)) for a in f.read().split()]).reshape(12, 78) * 2.0 ** -96
                P = F0 @ fit * (15 / 16) ** 2
                if side == 'B':
                    P[6:] *= -1
                print('             fitted chart at the epoch against the stored integers: max |difference| %.1e, '
                      'largest entry %.3f' % (np.abs(P - stored).max(), np.abs(stored).max()))
    print('   (in brackets: relative difference from the saved value)')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--work', required=True)
    ap.add_argument('--taylor-pilot', default=None)
    ap.add_argument('--native', default=None, help='applications/sjsu/native, for section 6')
    ap.add_argument('--only-chart', action='store_true', help='run section 6 alone')
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    W = args.work
    if args.only_chart:
        chart_example(W, args.native)
        return
    kappa, c, q, w = pilot.planar_center()
    q0, v0 = pilot.physical_state(c, q, w)
    x0 = np.concatenate([q0.ravel(), v0.ravel()])

    def g(x):
        return kappa * x / np.linalg.norm(x) ** 3

    def rhs(t, y):
        Q = y[:6].reshape(3, 2)
        ind = sum(c[j] * g(Q[j]) for j in range(3))
        A = np.zeros((3, 2))
        for i in range(3):
            A[i] = -g(Q[i]) - ind
            for j in range(3):
                if j != i:
                    A[i] -= c[j] * g(Q[i] - Q[j])
        return np.concatenate([y[6:], A.ravel()])

    def end_state(scheme, h, n, Q=q, Wv=w, frame=None):
        pre = pilot.run(W, 'validate', 2, scheme, h, 1, n, kappa, c, Q, Wv, F0_phys=frame)
        _, qs, ws = pilot.read_states(pre, 2)
        qq, vv = pilot.physical_state(c, qs[-1], ws[-1])
        return np.concatenate([qq.ravel(), vv.ravel()]), pilot.read_summary(pre), (qs[-1], ws[-1])

    print('1. Map against DOP853 on the Sun-relative equations, 200 years')
    Tend = 200.0
    ref = solve_ivp(rhs, [0, Tend], x0, method='DOP853', rtol=1e-13, atol=1e-15).y[:, -1]
    for scheme, h in ((4, 1.0), (4, 0.5), (4, 0.25), (2, 0.25), (1, 0.125), (864, 1.0), (864, 0.5), (864, 0.25)):
        y, s, _ = end_state(scheme, h, int(round(Tend / h)))
        print('   %-6s h = %-5g  max |difference| %.3e   max relative energy error %.1e'
              % ('ABA864' if scheme == 864 else 'SABA%d' % scheme, h, np.abs(y - ref).max(), s['dE']))

    print('2. Tangent map against central differences of the map, 100 years, h = 1/2')
    h, n = 0.5, 200
    _, s, _ = end_state(4, h, n, frame=np.eye(12))
    Phi = s['Fend']
    worst = 0.0
    for k in range(12):
        d = 1e-6 * max(1.0, abs(x0[k]))
        diff = []
        for sgn in (1, -1):
            x = x0.copy(); x[k] += sgn * d
            Q, V = x[:6].reshape(3, 2), x[6:].reshape(3, 2)
            diff.append(end_state(4, h, n, Q=Q, Wv=pilot.kepler_velocity(c, V))[0])
        worst = max(worst, np.abs((diff[0] - diff[1]) / (2 * d) - Phi[:, k]).max() / np.abs(Phi).max())
    print('   relative mismatch %.2e (largest entry of the derivative %.3g)' % (worst, np.abs(Phi).max()))
    print('   max |F^{-1} F - I| %.2e' % s['defect'])

    print('3. Eccentricities of the validated planar run (physical elements)')
    for T, pl, name, band in TARGETS:
        vals = {}
        for scheme, h in ((4, 1.0), (4, 0.5), (4, 0.25), (864, 0.5)):
            _, _, (qe, we) = end_state(scheme, np.sign(T) * h, int(round(abs(T) / h)))
            Q, V = pilot.physical_state(c, qe, we)
            mu = kappa * (1 + c[pl])
            inva = 2 / np.linalg.norm(Q[pl]) - V[pl] @ V[pl] / mu
            h2 = (Q[pl][0] * V[pl][1] - Q[pl][1] * V[pl][0]) ** 2
            vals[scheme, h] = np.sqrt(1 - h2 * inva / mu)
        rich = vals[4, 0.25] + (vals[4, 0.25] - vals[4, 0.5]) / 3
        print('   %s at %+d yr: h=1 %.9f  h=1/2 %.9f  h=1/4 %.9f  limit %.9f  validated [%.7f, %.7f]  inside: %s'
              % (name, T, vals[4, 1.0], vals[4, 0.5], vals[4, 0.25], rich, band[0], band[1], band[0] <= rich <= band[1]))
        print('      ABA864 h=1/2 %.9f  inside: %s' % (vals[864, 0.5], band[0] <= vals[864, 0.5] <= band[1]))

    print('4. Second variation against central differences of the tangent map, 200 years, ABA864, h = 1/2')
    import curvature
    Lam, _, _ = pilot.mats(c, 2)
    n = 400
    _, _, Z, _, _ = curvature.run(W, 'validate_curv', 864, 0.5, 1, n, kappa, c, q, w, np.linalg.inv(Lam))
    worst = scale = 0.0
    for b in (0, 3, 7, 10):
        d = 1e-6 * max(1.0, abs(x0[b]))
        D = []
        for sgn in (1, -1):
            x = x0.copy(); x[b] += sgn * d
            Q, V = x[:6].reshape(3, 2), x[6:].reshape(3, 2)
            D.append(end_state(864, 0.5, n, Q=Q, Wv=pilot.kepler_velocity(c, V), frame=np.eye(12))[1]['Fend'])
        FD = (D[0] - D[1]) / (2 * d)
        for a in range(12):
            p = curvature.PAIRS.index((min(a, b), max(a, b)))
            worst = max(worst, np.abs(2 * Z[-1][:, p] - FD[:, a]).max())
            scale = max(scale, np.abs(FD[:, a]).max())
    print('   relative mismatch %.2e (largest entry of the second derivative %.3g)' % (worst / scale, scale))

    if args.taylor_pilot:
        print('5. Map and derivative against the Taylor pilot (quarter-year steps, 96-bit low orders)')
        seed = os.path.join(W, 'taylor_identity.txt')
        with open(seed, 'w') as f:                # the frame 2^-14 I, as integers times 2^60
            f.write(' '.join(str((1 << 46) if i == j else 0) for i in range(12) for j in range(12)) + '\n')
        text = subprocess.run([args.taylor_pilot, '1', '0', '2000', '1000', seed], check=True,
                              capture_output=True, text=True).stdout
        ref = {}
        for line in text.splitlines():
            p = line.split()
            if p[0] == 'SNAP':
                x = [int.from_bytes(bytes.fromhex(a), 'big', signed=True) / 2.0 ** 96 for a in p[2:14]]
                ref[int(p[1])] = (np.array(x), np.array([float.fromhex(a) for a in p[14:158]]).reshape(12, 12) * 2.0 ** 14)
        print('   initial state: max |difference| %.1e' % np.abs(x0 - ref[0][0]).max())
        for Tend in (1000, 2000):
            for scheme, h in ((4, 1.0), (4, 0.5), (4, 0.25), (864, 1.0), (864, 0.5), (864, 0.25)):
                y, s, _ = end_state(scheme, h, int(round(Tend / h)), frame=np.eye(12))
                print('   %4d yr  %-6s h = %-5g  state %.3e   derivative (relative) %.3e'
                      % (Tend, 'ABA864' if scheme == 864 else 'SABA%d' % scheme, h, np.abs(y - ref[Tend][0]).max(),
                         np.abs(s['Fend'] - ref[Tend][1]).max() / np.abs(ref[Tend][1]).max()))

    if args.native:
        chart_example(W, args.native)


if __name__ == '__main__':
    main()
