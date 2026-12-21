#!/usr/bin/env python3
"""The three-body critical angle along the planar Table 1 orbit.

Reads the states written by `sjsu_tangent` (one record per block) and follows

    sigma = 3 lambda_J - 5 lambda_S - 7 lambda_U + 2 phi_5 + 7 phi_6,

where lambda_i are the mean longitudes of the Poincare elements and phi_5, phi_6 are the phases of
the two leading secular modes. The mode phases replace the perihelion longitudes of Jupiter and
Saturn: Saturn's perihelion swings quickly whenever its eccentricity is small, which would defeat
sparse sampling. The modes come from a linear least-squares fit of the three eccentricity vectors
to three complex exponentials on an initial window.

Floating-point diagnostics only.

Usage: python3 resonance.py --states PREFIX.states.bin [--smooth 1e6] [--out summary.json]
"""
import argparse
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pilot  # noqa: E402


def elements(kappa, c, qs, ws):
    n = len(qs)
    lam = np.zeros((3, n)); z = np.zeros((3, n), dtype=complex); a = np.zeros((3, n))
    for i in range(3):
        mu = kappa * (1 + c[i])
        x, y, vx, vy = qs[:, i, 0], qs[:, i, 1], ws[:, i, 0], ws[:, i, 1]
        r = np.hypot(x, y); v2 = vx ** 2 + vy ** 2; hz = x * vy - y * vx
        a[i] = 1 / (2 / r - v2 / mu)
        ex = (vy * hz) / mu - x / r; ey = (-vx * hz) / mu - y / r
        e = np.hypot(ex, ey); vp = np.arctan2(ey, ex)
        f = np.arctan2(y, x) - vp
        E = 2 * np.arctan2(np.sqrt(1 - e) * np.sin(f / 2), np.sqrt(1 + e) * np.cos(f / 2))
        lam[i] = E - e * np.sin(E) + vp
        z[i] = e * np.exp(1j * vp)
    return lam, z, a


def line(sig, t, lo, hi):
    """Frequency of the strongest spectral line of `sig` in [lo, hi] rad/yr (Hann window)."""
    win = np.hanning(len(t))
    best, span = None, None
    fs = np.linspace(lo, hi, 2001)
    for _ in range(5):
        amp = np.abs((sig * win)[None, :] @ np.exp(-1j * np.outer(t, fs))).ravel()
        k = int(np.argmax(amp))
        best = fs[k]
        span = fs[1] - fs[0]
        fs = np.linspace(best - 2 * span, best + 2 * span, 201)
    return best


def smooth(x, m):
    ker = np.ones(m) / m
    return np.convolve(x, ker, mode='valid')


def pendulum(kappa, c, ts, dev, am, periods):
    """Compare the libration with a pendulum in the resonant action.

    If sigma = k . lambda + (slow phases) with k = (3, -5, -7) librates, the Poincare actions
    L_i = sigma_i sqrt(mu_i a_i) move along k, so the mean semimajor axes oscillate in phase with the
    rate of sigma:  da_i = s_i d(sigma-dot),  s_i = 2 a_i k_i / (L_i D),  D = -3 sum_j k_j^2 n_j / L_j.
    The measured s_i is the ratio of the Fourier amplitudes of a_i and of sigma-dot at the libration
    frequency. Mean motions come from Kepler's law at the mean axes.
    """
    if len(periods) < 3:
        return None
    from scipy.special import ellipk
    step = max(1, int(1e5 / abs(ts[1] - ts[0])))
    tt, sg = ts[::step], dev[::step]
    win = np.hanning(len(tt))
    amp = lambda x, w: 2 * np.sum(x * win * np.exp(-1j * w * tt)) / np.sum(win)
    w_mean = 2 * np.pi / np.mean(periods)
    grid = np.linspace(0.9 * w_mean, 1.1 * w_mean, 4001)
    w_lib = grid[int(np.argmax([abs(amp(sg, w)) for w in grid]))]
    k = np.array([3.0, -5.0, -7.0])
    aref = np.array([x.mean() for x in am])
    n = np.sqrt(kappa * (1 + c) / aref ** 3)
    L = c / (1 + c) * np.sqrt(kappa * (1 + c) * aref)
    D = -3 * np.sum(k * k * n / L)
    predicted = 2 * aref * k / L / D
    s1 = amp(sg, w_lib)
    measured = [amp(x[::step] - x.mean(), w_lib) / (1j * w_lib * s1) for x in am]
    A = 0.5 * (dev.max() - dev.min())
    w0 = 4 * ellipk(np.sin(A / 2) ** 2) * w_lib / (2 * np.pi)
    return {
        'libration_line_period_yr': float(2 * np.pi / w_lib),
        'sigma_amplitude_rad': float(A),
        'small_amplitude_period_yr': float(2 * np.pi / w0),
        'axis_per_sigma_rate_measured_AU_yr_per_rad': [[float(x.real), float(x.imag)] for x in measured],
        'axis_per_sigma_rate_pendulum_AU_yr_per_rad': [float(x) for x in predicted],
        'axis_excursion_on_this_orbit_AU': [float(abs(x) * 2 * w0 * np.sin(A / 2)) for x in predicted],
        'separatrix_half_width_AU': [float(abs(x) * 2 * w0) for x in predicted],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--states', required=True)
    ap.add_argument('--smooth', type=float, default=1e6)
    ap.add_argument('--fit-window', type=float, default=4e6)
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    kappa, c, _, _ = pilot.planar_center()
    prefix = args.states[:-len('.states.bin')]
    t, qs, ws = pilot.read_states(prefix, 2)
    sign = 1.0 if t[-1] > 0 else -1.0
    lam, z, a = elements(kappa, c, qs, ws)
    dt = abs(t[1] - t[0])
    nfit = min(len(t), int(args.fit_window / dt))
    tf = t[:nfit]
    # secular lines: Jupiter is led by g5, Saturn by g6, Uranus by g7
    g5 = line(z[0, :nfit], tf, 1.5e-5, 2.6e-5)
    g6 = line(z[1, :nfit], tf, 1.2e-4, 1.6e-4)
    g7 = line(z[2, :nfit], tf, 0.8e-5, 1.4e-5)
    basis = np.exp(1j * np.outer(tf, [g5, g6, g7]))
    amp = np.array([np.linalg.lstsq(basis, z[i, :nfit], rcond=None)[0] for i in range(3)])
    u = np.linalg.solve(amp, z)                                  # mode variables, modulus close to 1
    # phases of Jupiter's g5 term and of Saturn's g6 term (their leading terms)
    ph = np.array([amp[0, 0] * u[0], amp[1, 1] * u[1]])
    ph = ph / np.abs(ph)
    carrier = np.exp(1j * (3 * lam[0] - 5 * lam[1] - 7 * lam[2])) * ph[0] ** 2 * ph[1] ** 7
    m = max(1, int(args.smooth / dt))
    cs = smooth(carrier, m)
    ts = smooth(t, m)
    sigma = np.unwrap(np.angle(cs))
    coherence = np.abs(cs)
    am = [smooth(a[i], m) for i in range(3)]
    aU = am[2]
    centre = np.angle(np.mean(np.exp(1j * sigma)))
    dev = np.angle(np.exp(1j * (sigma - centre)))
    # libration period: upward passages through the centre, with hysteresis at a third of the amplitude
    thr = 0.33 * np.percentile(np.abs(dev), 95)
    state, ups = 0, []
    for k in range(len(dev)):
        if dev[k] < -thr:
            state = -1
        elif dev[k] > thr and state == -1:
            state = 1
            ups.append(ts[k])
    periods = np.abs(np.diff(ups)) if len(ups) > 1 else np.array([])
    librates = abs(sigma[-1] - sigma[0]) < 2 * np.pi and sigma.max() - sigma.min() < 2 * np.pi
    pend = pendulum(kappa, c, ts, dev, am, periods) if librates else None
    nwin = 10
    edges = np.linspace(0, len(ts), nwin + 1).astype(int)
    windows = []
    for k in range(nwin):
        s = slice(edges[k], edges[k + 1])
        windows.append({'t_from': float(ts[s][0]), 't_to': float(ts[s][-1]),
                        'sigma_min': float(dev[s].min()), 'sigma_max': float(dev[s].max()),
                        'aU_mean_min': float(aU[s].min()), 'aU_mean_max': float(aU[s].max())})
    out = {
        'states': os.path.basename(args.states), 'years': float(t[-1]), 'sample_years': dt,
        'smoothing_years': args.smooth,
        'g5_g6_g7_rad_per_yr': [g5, g6, g7],
        'mean_motion_combination_rad_per_yr': None,
        'sigma_centre_rad': float(centre), 'sigma_total_range_rad': float(sigma.max() - sigma.min()),
        'sigma_deviation_min_max_rad': [float(dev.min()), float(dev.max())],
        'net_drift_rad': float(sigma[-1] - sigma[0]),
        'librates': bool(librates),
        'libration_or_circulation_periods_yr': {'count': int(len(periods)),
                                 'min': float(periods.min()) if len(periods) else None,
                                 'mean': float(periods.mean()) if len(periods) else None,
                                 'median': float(np.median(periods)) if len(periods) else None,
                                 'max': float(periods.max()) if len(periods) else None},
        'coherence_min': float(coherence.min()),
        'aU_running_mean_range_AU': [float(aU.min()), float(aU.max())],
        'pendulum': pend,
        'windows': windows,
    }
    print(json.dumps({k: v for k, v in out.items() if k != 'windows'}, indent=1))
    print('   window (Myr)            sigma - centre (rad)        running mean a_U (AU)')
    for wdw in windows:
        print('   [%8.1f, %8.1f]   [%+.3f, %+.3f]   [%.7f, %.7f]' % (wdw['t_from'] / 1e6, wdw['t_to'] / 1e6,
              wdw['sigma_min'], wdw['sigma_max'], wdw['aU_mean_min'], wdw['aU_mean_max']))
    if args.out:
        with open(args.out, 'w') as f:
            json.dump(out, f, indent=1)
        step = max(1, len(ts) // 2000)                             # a short series for plotting
        np.savetxt(args.out[:-5] + '.series.csv',
                   np.stack([ts, sigma - centre, am[0], am[1], am[2]], axis=1)[::step],
                   delimiter=',', fmt=['%.0f', '%.5f', '%.9f', '%.9f', '%.9f'], comments='',
                   header='years,sigma_minus_centre_rad,mean_axis_J_AU,mean_axis_S_AU,mean_axis_U_AU')


if __name__ == '__main__':
    main()
