#!/usr/bin/env python3
"""Checks of the pilot against independent computations and against the validated values quoted in
docs/explorations/sjsu-full-validated-integration.md.

1. The map against an explicit Runge-Kutta solution (DOP853) of the Sun-relative equations
     q_i'' = -g(q_i) - sum_j c_j g(q_j) - sum_{j != i} c_j g(q_i - q_j),  g(x) = kappa x / |x|^3.
2. The tangent map against central differences of the map, and F^{-1} F against the identity.
3. Three eccentricities of the validated planar run, by Richardson extrapolation in h^2.

Usage: python3 validate.py --work DIR
"""
import argparse
import os
import sys

import numpy as np
from scipy.integrate import solve_ivp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pilot  # noqa: E402

TARGETS = ((+577072, 0, 'e_J', (0.0259920, 0.0259921)),
           (-17500, 1, 'e_S', (0.0853437, 0.0853438)),
           (-500000, 2, 'e_U', (0.0039403, 0.0039404)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--work', required=True)
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    W = args.work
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
    for scheme, h in ((4, 1.0), (4, 0.5), (4, 0.25), (2, 0.25), (1, 0.125)):
        y, s, _ = end_state(scheme, h, int(round(Tend / h)))
        print('   SABA%d  h = %-5g  max |difference| %.3e   max relative energy error %.1e'
              % (scheme, h, np.abs(y - ref).max(), s['dE']))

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
        for h in (1.0, 0.5, 0.25):
            _, _, (qe, we) = end_state(4, np.sign(T) * h, int(round(abs(T) / h)))
            Q, V = pilot.physical_state(c, qe, we)
            mu = kappa * (1 + c[pl])
            inva = 2 / np.linalg.norm(Q[pl]) - V[pl] @ V[pl] / mu
            h2 = (Q[pl][0] * V[pl][1] - Q[pl][1] * V[pl][0]) ** 2
            vals[h] = np.sqrt(1 - h2 * inva / mu)
        rich = vals[0.25] + (vals[0.25] - vals[0.5]) / 3
        print('   %s at %+d yr: h=1 %.9f  h=1/2 %.9f  h=1/4 %.9f  limit %.9f  validated [%.7f, %.7f]  inside: %s'
              % (name, T, vals[1.0], vals[0.5], vals[0.25], rich, band[0], band[1], band[0] <= rich <= band[1]))


if __name__ == '__main__':
    main()
