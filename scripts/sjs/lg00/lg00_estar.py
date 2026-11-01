#!/usr/bin/env python3
"""LG00-T2: the torus T' on the exact energy E* = H11(Table 3 point) (untrusted tooling).

E* is the exact value of (11) at LG00's Table 3 decimals (as Fractions).  The multiprecision Newton of
lg00_hptorus solves at a fixed frequency omega = lam * omega_2,c (r', 1); the energy <h(K)> is its output.  A secant
on lam (energy linear in lam to ~1e-24 relative here) moves the torus onto E*: lam = 1 (the start torus), lam = 1 + D,
then the predicted lam*, each warm-started from START.  Energies are exact grid means (Fractions).
Output OUT: the lg00_hptorus pickle of the torus at lam*, plus lam (string), its energy and E* (num/den strings).
Usage: python3 -I lg00_estar.py START OUT.pkl [steps]   (START: lg00_hptorus_sqrt_N512h.pkl, N = 512; or a
double-precision torus START.npz of lg00_torus.py, first solved at lam = 1 with 5 steps at N = 512 and saved as
OUT.start.pkl).  The chart is always T''s (results/lg00_torus_N128.npz): one chart for both tori (LG00-CONF TF1).
LG00_GAMMA=2 (lg00_data) selects Gamma'' for T''.
"""
import os, sys, time, pickle
import numpy as np
import mpmath as mp
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lg00_hptorus as HP       # noqa: E402
import lg00_chart as CH         # noqa: E402
import lg00_data as D           # noqa: E402

D_LAM = mp.mpf("1e-12")


def estar():
    x1, x2 = F(D.TABLE3["xi1"]), F(D.TABLE3["xi2"])
    y1, y2 = F(D.TABLE3["eta1"]), F(D.TABLE3["eta2"])
    return sum(c * x1 ** a * x2 ** b * y1 ** e * y2 ** f for c, (a, b, e, f) in D.coeffs())


def energy(T):
    E, h, _ = T.residual()
    err = max(float(np.abs(HP.flt(e)).max()) for e in E)
    return F(int(sum(h.ravel())), HP.ONE * T.N * T.N), err


def solve(start, chart, npz, lam, steps, N=512):
    T = HP.HPTorus(pickle.load(open(start, "rb"))["N"] if start else N, chart, npz, start)
    om = [x * lam for x in T.om_mp]
    T.om_mp = om
    T.om_f = np.array([float(x) for x in om])
    T.om_fx = [HP.fx(x) for x in om]
    for _ in range(steps):
        T.step()
    e, err = energy(T)
    print("lam - 1 = %s: <h(K)> = %.20e, |E| = %.3e" % (mp.nstr(lam - 1, 20), float(e), err), flush=True)
    return T, e


def dump(T, chart, path, **extra):
    with open(path, "wb") as f:
        pickle.dump(dict(N=T.N, P=HP.P, U=T.U, V=T.V, I0=T.I0, hist=T.hist, s=[str(x) for x in chart.s],
                         kappa=str(chart.kappa), ell=str(chart.ell), K=chart.K, form="sqrt",
                         Q=[[str(x) for x in r] for r in chart.Q], **extra), f)


def main():
    start, out = sys.argv[1], sys.argv[2]
    steps = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    Es = estar()
    print("E* = %.20e" % float(Es), flush=True)
    d = np.load(os.path.join(HERE, "results", "lg00_torus_N128.npz"))
    chart = CH.default_chart(d["I0"], form="sqrt")
    npz = os.path.join(HERE, "results", "lg00_torus_N128.npz")
    t = time.time()
    if start.endswith(".npz"):
        T0, _ = solve(None, chart, start, mp.mpf(1), 5)
        npz, start = start, out + ".start.pkl"
        dump(T0, chart, start)
        print("start torus solved at lam = 1:", start, flush=True)
    _, e1 = solve(start, chart, npz, mp.mpf(1), 0)
    _, e2 = solve(start, chart, npz, 1 + D_LAM, steps)
    slope = (mp.mpf(e2.numerator) / e2.denominator - mp.mpf(e1.numerator) / e1.denominator) / D_LAM
    lam = 1 + (mp.mpf(Es.numerator) / Es.denominator - mp.mpf(e1.numerator) / e1.denominator) / slope
    print("slope dE/dlam = %s (dE/E per dw/w = %s)" % (mp.nstr(slope, 12), mp.nstr(slope / (mp.mpf(e1.numerator) / e1.denominator), 6)), flush=True)
    T, e3 = solve(start, chart, npz, lam, steps)
    rel = float((e3 - Es) / Es)
    print("lam* - 1 = %s; (E - E*)/E* = %.3e; %.0f s" % (mp.nstr(lam - 1, 20), rel, time.time() - t), flush=True)
    dump(T, chart, out, lam=mp.nstr(lam, 60), energy=(str(e3.numerator), str(e3.denominator)),
         Estar=(str(Es.numerator), str(Es.denominator)))
    print("saved", out, flush=True)


if __name__ == "__main__":
    main()
