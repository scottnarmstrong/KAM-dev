#!/usr/bin/env python3
"""HD-METHOD-SCOPE: the secular exchange rate of the oscillator actions Gamma_i (float64, estimated; Apache-2.0).

The first-order rate of Gamma_i = (xi_i^2 + eta_i^2)/2 that no fast-angle normal form removes is the secular one,
{Gamma_i, <P>} with <P> = mu <f> the average of P = mu f over both mean longitudes (the k = 0 mode):

    {Gamma_i, <P>} = xi_i d<P>/d eta_i - eta_i d<P>/d xi_i       (the pair (xi_i, eta_i) is canonical).

AMD conservation of the secular system gives {Gamma_c, <P>} = -{Gamma_b, <P>} (checked).  <f> is the angle average
on an N1 x N2 grid of LP's chart (`holo_margin.chart_parts`, `kepler`, `qp`), derivatives by central differences.
Over the states Lam = Lam_hat, (xi_c, eta_c) = sqrt(2 Gamma_c) (1, 0), (xi_b, eta_b) = sqrt(2 Gamma_b) (cos phi,
sin phi), phi on a grid, it prints max_phi |{Gamma_i, <P>}| and the drift bound max |rate| T over 1e3 yr.
Usage: python3 -I secular_rate.py [--N1=512] [--N2=64] [--ec=0.106,0.19,0.37,0.66] [--eb=0.101,0.145,0.23]
"""
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hd11964_model as HM  # noqa: E402
import holo_margin as HG  # noqa: E402

T_UNITS = 6741.897250789139


def opt(name, default):
    return next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--%s=" % name)), default)


def avg_f(nu, Lam, xi, eta, N1, N2):
    lc = np.linspace(0, 2 * np.pi, N1, endpoint=False)[:, None]
    lb = np.linspace(0, 2 * np.pi, N2, endpoint=False)[None, :]
    out = []
    for j, lam in ((0, lc), (1, lb)):
        k, _, v0, v1 = HG.chart_parts(np.array(Lam[j]), np.array(xi[j]), np.array(eta[j]))
        F, res = HG.kepler(np.broadcast_to(lam, lam.shape).astype(complex).copy(), v0, v1)
        q0, q1, p0, p1, _ = HG.qp(nu[j], Lam[j], k, v0, v1, F)
        out.append((q0.real, q1.real, p0.real, p1.real))
    (q0c, q1c, p0c, p1c), (q0b, q1b, p0b, p1b) = out
    kin = ((p0c + p0b) ** 2 + (p1c + p1b) ** 2) / 2
    dist = np.sqrt((q0c - q0b) ** 2 + (q1c - q1b) ** 2)
    return float(np.mean(kin - nu[0] * nu[1] / dist))


def gamma_of_e(L, e):
    return L * (1 - math.sqrt(1 - e * e))


def main():
    m = HM.Model()
    nu = [float(HM.R(x)) for x in m.nu]
    mu = float(HM.R(m.mu))
    Lam = [float(m.Lam(i)) for i in range(2)]
    N1, N2 = int(opt("N1", "512")), int(opt("N2", "64"))
    ecs = [float(x) for x in opt("ec", "0.106,0.19,0.37,0.66").split(",")]
    ebs = [float(x) for x in opt("eb", "0.101,0.145,0.23").split(",")]
    phis = np.linspace(0, 2 * np.pi, 12, endpoint=False)
    dh = 1e-4
    print("mu", mu, "nu", nu, "Lam", Lam, "grid", N1, N2, "T (1e3 yr)", T_UNITS)
    for ec in ecs:
        for eb in ebs:
            Gc, Gb = gamma_of_e(Lam[0], ec), gamma_of_e(Lam[1], eb)
            if Gc + Gb > 0.06:
                continue
            xc, rb = math.sqrt(2 * Gc), math.sqrt(2 * Gb)
            worst_c = worst_b = 0.0
            amd = 0.0
            for phi in phis:
                xb, yb = rb * math.cos(phi), rb * math.sin(phi)

                def F(dxc=0.0, dyc=0.0, dxb=0.0, dyb=0.0):
                    return avg_f(nu, Lam, [xc + dxc, xb + dxb], [dyc, yb + dyb], N1, N2)
                dFc_y = (F(dyc=dh) - F(dyc=-dh)) / (2 * dh)
                dFb_x = (F(dxb=dh) - F(dxb=-dh)) / (2 * dh)
                dFb_y = (F(dyb=dh) - F(dyb=-dh)) / (2 * dh)
                rc = mu * xc * dFc_y                                  # eta_c = 0
                rbr = mu * (xb * dFb_y - yb * dFb_x)
                worst_c, worst_b = max(worst_c, abs(rc)), max(worst_b, abs(rbr))
                amd = max(amd, abs(rc + rbr))
            print("e_c %.3f e_b %.3f  Gamma (%.2e, %.2e)  max|{Gamma_c,<P>}| %.3e  max|{Gamma_b,<P>}| %.3e  "
                  "|sum| %.1e  drift over 1e3 yr: dGamma_c %.2e (de_c ~ %.1e)" % (
                      ec, eb, Gc, Gb, worst_c, worst_b, amd, worst_c * T_UNITS,
                      worst_c * T_UNITS / (Lam[0] * ec / math.sqrt(1 - ec * ec))), flush=True)


if __name__ == "__main__":
    main()
