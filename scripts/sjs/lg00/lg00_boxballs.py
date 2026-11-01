#!/usr/bin/env python3
"""LG00-T2: the box disc pass of LG00-CONF's `checkBoxDeriv` (CF2, CF3) in the exact mirror (untrusted tooling).

The jet of the chart's Hamiltonian (one chart for both tori: T''s, results/lg00_torus_N128.npz) is compiled as in
lg00_gen.run; the disc pass `slp_balls` (SO's toy_arith mirror of `HamJet.prog.balls`) runs on the polydisc of a box
B = [lo, hi] (centre (lo + hi)/2, radius (hi - lo)/2 + PAD) with the angle strip of width RHO; the slot balls of
dH/da2 (`J.d1[3]`) and dH/da1 (`J.d1[2]`) give m = -(re + r) and M = |re| + |im| + r, as `boxSlotsOk` reads them.
Then the cone RB3 with the torus ranges given (lo/hi per torus).
Usage: python3 -I lg00_boxballs.py lo0 hi0 lo1 hi1 [RHO]   (prints m, M; RHO default 1/1000000)
"""
import os, sys, time
import numpy as np
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lg00_gen as G            # noqa: E402  (installs the sqrt mirror)
import lg00_chart as CH         # noqa: E402
import adv_jet                  # noqa: E402
import toy_arith as TA          # noqa: E402

PAD = F(1, 10 ** 6)


def jet():
    d = np.load(os.path.join(HERE, "results", "lg00_torus_N128.npz"))
    ch = CH.default_chart(d["I0"], form="sqrt")
    J = adv_jet.jet(2, ch.hamexpr())
    J["prog"] = [tuple(op) if op[0] != "char" else ("char", tuple(op[1])) for op in J["prog"]]
    return J


def box_bounds(J, ops, lo, hi, rho):
    w = G.weight_for(rho, G.EXP_HALV, G.EXP_ORDER)
    centre = [(lo[j] + hi[j]) / 2 for j in range(2)]
    radius = [(hi[j] - lo[j]) / 2 + PAD for j in range(2)]
    bs = TA.slp_balls(2, ops, w, centre, radius, G.EXP_ORDER)
    if bs is None:
        return None
    (c2, r2), (c1, r1) = bs[J["d1"][3]], bs[J["d1"][2]]
    re2 = F(c2[0]) if isinstance(c2, tuple) else F(c2.real)
    m = -(re2 + F(r2))
    re1, im1 = (F(c1[0]), F(c1[1])) if isinstance(c1, tuple) else (F(c1.real), F(c1.imag))
    M = abs(re1) + abs(im1) + F(r1)
    return dict(m=m, M=M, w=w, centre=centre, radius=radius, r2=float(r2), r1=float(r1))


def main():
    lo = [F(sys.argv[1]), F(sys.argv[3])]
    hi = [F(sys.argv[2]), F(sys.argv[4])]
    rho = F(sys.argv[5]) if len(sys.argv) > 5 else F(1, 10 ** 6)
    t = time.time()
    J = jet()
    ops = G.toy_ops(J["prog"])
    print("jet: %d slots (%.0f s)" % (len(J["prog"]), time.time() - t), flush=True)
    b = box_bounds(J, ops, lo, hi, rho)
    if b is None:
        print("disc pass failed")
        return
    print("box %s x %s, rho %s: m = %.4f (radius %.3e), M = %.4f (radius %.3e), M/m = %.4f (%.0f s)" % (
        [float(x) for x in (lo[0], hi[0])], [float(x) for x in (lo[1], hi[1])], rho, float(b["m"]), b["r2"],
        float(b["M"]), b["r1"], float(b["M"] / b["m"]), time.time() - t))


if __name__ == "__main__":
    main()
