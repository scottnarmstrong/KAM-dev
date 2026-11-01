#!/usr/bin/env python3
"""LG00-T2: feasibility of the confinement facts of LG00-CONF (design section 4, revision 2) (untrusted tooling).

Double-precision estimates with the Lean formulas (`polyMagUp`, `polyDerivUp`: coefficient bound |re| + |im|;
env LG00_L restricts to the modes the emitted embedding keeps at L digits), in the certificate's chart
(lg00_chart: phi = 2 pi theta, I = I_c + ell a; the embedding has angleDeg -1, so its angle displacement is u / 2pi with
modes e^{2 pi i k.theta}, and its actions are (I0 - I_c + v)/ell).  Per torus (a pickle of lg00_hptorus / lg00_estar):
  lam    real-torus row sums of |d_j U_i| (TF4, no strip weights): max_i sum_j sum_{k half} 2 |k_j| |c_k^i|
  Lam    the a1 row (TF5): sum_j sum_{k half} 4 pi |k_j| |c_k^{a1}|
  Ubar   sup |U| (TF6): max_i sum_{k half} 2 |c_k^i| / 2pi
  a1(t0) the emitted a1 at the initial angle (TF7), and the a-ranges centre -/+ (sup|A - c| + mu) (the shrunk radii)
Common: the initial point (X0 = Q^T xi, Y0 = Q^{-1} eta from Table 3), the box B chosen for the cone RB3 with margin
CONE, m = min(-dHc/da2) and M = max |dHc/da1| over theta in T^2, a in B (grid, Hc = (kappa/ell) h, so
dHc/da = kappa dh/dI), CF1, RB1-RB4, TR1, TR2.
The certificate's domain radius must cover the actions on the complex strip (checkEmbedding), so lo/hi use the
radii of the dry run when given (env LG00_RADII_LOWER / LG00_RADII_UPPER = "r1,r2"; else the real sup + mu).
Usage: python3 -I lg00_conf_facts.py LOWER.pkl [UPPER.pkl]   (env LG00_DISP, default 1e-10; rhoInf 29/5000000)
"""
import os, sys, math, pickle
import numpy as np
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lg00_data as D           # noqa: E402
import lg00_chart as CH         # noqa: E402
import lg00_torus as TT         # noqa: E402

MU = 1e-5
RHO_INF = 29 / 5000000
DISP = float(F(os.environ.get("LG00_DISP", "1/10000000000")))
CONE = 1.3                      # RB3 margin factor: m * margin >= CONE * M * Wd


def chart():
    d = np.load(os.path.join(HERE, "results", "lg00_torus_N128.npz"))
    return CH.default_chart(d["I0"], form="sqrt")


def nrm(c):
    """the Lean `CC.normUp`: |re| + |im| (not the modulus)."""
    return abs(c.real) + abs(c.imag)


def torus_facts(pkl, ch, t0, radii=None):
    d = pickle.load(open(pkl, "rb"))
    keep = None
    if os.environ.get("LG00_L"):            # only the modes the emitted embedding keeps at L digits
        import lg00_gen as G
        keep, _ = G.TorusData(pkl).kept(29 / 5000, int(os.environ["LG00_L"]))
    N, P = d["N"], d["P"]
    k = np.fft.fftfreq(N, 1 / N).astype(int)
    one = float(1 << P)
    ell = float(ch.ell)
    lam_rows, ubar_rows = [], []
    for i in range(2):
        re, im = d["U"][i]
        s_d, s_0 = [0.0, 0.0], 0.0
        for a in range(N):
            for b in range(N):
                k1, k2 = k[a], k[b]
                if not (k1 > 0 or (k1 == 0 and k2 > 0)) or (keep is not None and not keep[a, b]):
                    continue
                c = nrm(complex(int(re[a, b]) / one, int(im[a, b]) / one))
                s_d[0] += 2 * abs(k1) * c
                s_d[1] += 2 * abs(k2) * c
                s_0 += 2 * c
        lam_rows.append(s_d[0] + s_d[1])
        ubar_rows.append(s_0 / (2 * math.pi))
    out = dict(lam=max(lam_rows), Ubar=max(ubar_rows))
    cen, sup = [], []
    for j in range(2):
        re, im = d["V"][j]
        z = (int(d["I0"][j]) / one - float(ch.Ic[j])) / ell
        sd, s0, val = [0.0, 0.0], 0.0, z
        for a in range(N):
            for b in range(N):
                k1, k2 = k[a], k[b]
                if not (k1 > 0 or (k1 == 0 and k2 > 0)) or (keep is not None and not keep[a, b]):
                    continue
                c = complex(int(re[a, b]) / one, int(im[a, b]) / one) / ell
                sd[0] += 4 * math.pi * abs(k1) * nrm(c)
                sd[1] += 4 * math.pi * abs(k2) * nrm(c)
                s0 += 2 * abs(c)
                if j == 0:
                    val += 2 * (c * np.exp(2j * math.pi * (k1 * t0[0] + k2 * t0[1]))).real
        cen.append(z)
        sup.append(s0)
        if j == 0:
            out["Lam"] = sd[0] + sd[1]
            out["a1_t0"] = val
    out["centre"], out["sup"] = cen, sup
    r = radii or [sup[j] + MU for j in range(2)]
    out["radius"] = r
    out["lo"] = [cen[j] - r[j] + MU / 2 for j in range(2)]           # LG00-CONF: lo = c - r + mu/2
    out["hi"] = [cen[j] + r[j] - MU / 2 for j in range(2)]
    return out


def initial_point(ch):
    xi = [F(D.TABLE3["xi1"]), F(D.TABLE3["xi2"])]
    eta = [F(D.TABLE3["eta1"]), F(D.TABLE3["eta2"])]
    Q = ch.Q
    Qi = CH.inv2(Q)
    X0 = [sum(Q[kk][j] * xi[kk] for kk in range(2)) for j in range(2)]          # X = Q^T xi
    Y0 = [sum(Qi[j][kk] * eta[kk] for kk in range(2)) for j in range(2)]        # Y = Q^{-1} eta
    I0 = [(X0[j] ** 2 + Y0[j] ** 2) / 2 for j in range(2)]
    a0 = [float((I0[j] - ch.Ic[j]) / ch.ell) for j in range(2)]
    t0 = [math.atan2(float(Y0[j]), float(X0[j])) / (2 * math.pi) for j in range(2)]
    return dict(I0=[float(x) for x in I0], a0=a0, t0=t0)


def der_bounds(ch, box, n_th=48, n_a=7):
    """m = min(-dHc/da2), M = max |dHc/da1| over theta in T^2, a in box (grid)."""
    Q = np.array([[float(x) for x in r] for r in ch.Q])
    Hm = TT.AAHam(TT.action_angle_form(Q))
    th = np.arange(n_th) / n_th
    t1, t2 = np.meshgrid(th, th, indexing="ij")
    phi = np.stack([2 * math.pi * t1, 2 * math.pi * t2], -1)
    kap, ell = float(ch.kappa), float(ch.ell)
    m, M = math.inf, 0.0
    for a1 in np.linspace(box[0][0], box[0][1], n_a):
        for a2 in np.linspace(box[1][0], box[1][1], n_a):
            I = np.empty(phi.shape)
            I[..., 0] = float(ch.Ic[0]) + ell * a1
            I[..., 1] = float(ch.Ic[1]) + ell * a2
            _, g, _ = Hm.derivs(phi, I)
            d1, d2 = kap * g[..., 2].real, kap * g[..., 3].real
            m = min(m, float((-d2).min()))
            M = max(M, float(np.abs(d1).max()))
    return m, M


def main():
    ch = chart()
    ip = initial_point(ch)
    print("initial point: I0 = %s, a0 = %s, theta0 = %s" % (ip["I0"], ip["a0"], ip["t0"]))
    corr = DISP / RHO_INF
    env = [os.environ.get("LG00_RADII_LOWER"), os.environ.get("LG00_RADII_UPPER")]
    tori = [torus_facts(p, ch, ip["t0"], [float(x) for x in e.split(",")] if e else None)
            for p, e in zip(sys.argv[1:3], env)]
    for name, t in zip(("lower", "upper"), tori):
        tr1 = t["lam"] + corr
        spread = (t["Lam"] + corr) * (t["Ubar"] + DISP) + DISP
        print("%s: lam %.4f, Lam %.4f, Ubar %.3e, a1(theta0) %.6f, centre %s, sup|A-c| %s, radius %s, lo %s, hi %s" % (
            name, t["lam"], t["Lam"], t["Ubar"], t["a1_t0"], ["%.6f" % x for x in t["centre"]],
            ["%.6f" % x for x in t["sup"]], ["%.5f" % x for x in t["radius"]], ["%.6f" % x for x in t["lo"]],
            ["%.6f" % x for x in t["hi"]]))
        print("   TR1 lam + corr = %.4f < 1: %s" % (tr1, tr1 < 1))
        if name == "lower":
            v = t["a1_t0"] + spread
            print("   TR2 lower: a1(theta0) + spread = %.6f < a0_1 = %.6f: %s (margin %.6f)" % (
                v, ip["a0"][0], v < ip["a0"][0], ip["a0"][0] - v))
        else:
            v = t["a1_t0"] - spread
            print("   TR2 upper: a0_1 = %.6f < a1(theta0) - spread = %.6f: %s (margin %.6f)" % (
                ip["a0"][0], v, ip["a0"][0] < v, v - ip["a0"][0]))
    lo, hi = tori[0], tori[-1]
    Wd = max(hi["hi"][0], lo["hi"][0]) - lo["lo"][0]
    # the box: a1 just outside both tori; a2 with the cone margin (iterate: m, M depend on the box)
    pad1 = 1e-4
    box = [[min(lo["lo"][0], hi["lo"][0]) - pad1, max(lo["hi"][0], hi["hi"][0]) + pad1],
           [lo["lo"][1], lo["hi"][1]]]
    for it in range(4):
        m, M = der_bounds(ch, box)
        mar = CONE * M * Wd / m
        box[1] = [min(lo["lo"][1] - mar, min(t["lo"][1] for t in tori)),
                  max(lo["hi"][1] + mar, max(t["hi"][1] for t in tori))]
        print("box it %d: m %.4f, M %.4f, M/m %.4f, Wd %.5f, a2 margin %.5f, B = %s" % (
            it, m, M, M / m, Wd, mar, [["%.5f" % x for x in r] for r in box]))
    m, M = der_bounds(ch, box, n_th=64, n_a=9)
    ok3 = [M * Wd < m * (box[1][1] - lo["hi"][1]), M * Wd < m * (lo["lo"][1] - box[1][0])]
    print("final: m %.4f, M %.4f; RB3 %s, ratios %.3f %.3f" % (
        m, M, ok3, m * (box[1][1] - lo["hi"][1]) / (M * Wd), m * (lo["lo"][1] - box[1][0]) / (M * Wd)))
    cf1 = [float(ch.Ic[j]) + float(ch.ell) * box[j][0] for j in range(2)]
    print("CF1 I_c + ell alpha = %s > 0: %s" % (cf1, all(x > 0 for x in cf1)))
    rb1 = all(box[j][0] <= t["lo"][j] and t["hi"][j] <= box[j][1] for t in tori for j in range(2))
    rb4 = all(box[j][0] <= ip["a0"][j] <= box[j][1] for j in range(2))
    print("RB1 %s, RB2 %s, RB4 %s" % (rb1, box[0][0] < lo["lo"][0] and hi["hi"][0] < box[0][1], rb4))


if __name__ == "__main__":
    main()
