#!/usr/bin/env python3
"""HD11964 phase 2 (HD-LAYER): the chart of one cell as Taylor x Fourier data, at high precision (untrusted).

One cell of design section 8 at the worst corner (e_c = 0.6): centre Lam = Lamhat - (rho + d) (corner -1-1),
xi_c = sqrt(2 Gam_c) with e_c = 0.6, eta_c = 0, xi_b = eta_b = 0; polydisc radii h (normalised slow variables
u = (dLam_c, dLam_b, dxi_c, deta_c, dxi_b, deta_b) / h, the cell is |u_j| <= 1).

For each planet j the chart (Lean `poincare nu 1`, `hd11964_model.chart_planet`) gives q_j, p_j as functions of
(lam_j; Lam_j, xi_j, eta_j). Their Taylor jets in the planet's three normalised slow variables (degree <= DJ)
are computed on a grid of N_j values of lam_j with mpmath at PREC bits (Kepler by Newton on jets), then their
Fourier coefficients by an exact integer DFT at scale 2^FB. Output (JSON): per planet and function the
coefficients c_k (|k| <= K_j) of each monomial, as integers at scale 2^FB, and the alias and tail estimates.

Usage: python3 -I tf_cell.py OUT.json [--Kc=140] [--Kb=20] [--Nc=512] [--Nb=64] [--ec=0.6] [--h_xc=3/100 ...] [--rot_b=3/5,4/5]
       python3 -I tf_cell.py OUT.json --plan=PLAN.json --cell=K [--R0=64/49] [--Kc --Kb --Nc --Nb] [--hscale=j:f,...]
       (a fitted-cover cell: centre, half-widths and frame from the plan, expanded on R0 x the cell)
Run under the 8 GB cap (systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10 ...).
Apache-2.0.
"""
import json
import os
import sys
import time
from fractions import Fraction as Fr

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hd11964_model as HM  # noqa: E402

PREC = 224
FB = 200          # fixed-point scale of the output coefficients
DJ = 4            # jet degree per planet (3 for the models, 4 for the remainder estimate)
if any(x.startswith("--DJ=") for x in sys.argv):   # HD-RUNG2: forward mode needs 3 + order + 1
    DJ = int(next(x for x in sys.argv if x.startswith("--DJ=")).split("=", 1)[1])


def opt(name, default):
    return next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--%s=" % name)), default)


# ---------------------------------------------------------------------------------------------- jets
def mons(nv, D):
    out = []
    for d in range(D + 1):
        def rec(prefix, left, k):
            if k == nv - 1:
                out.append(tuple(prefix + [left]))
                return
            for a in range(left, -1, -1):
                rec(prefix + [a], left - a, k + 1)
        rec([], d, 0)
    return out


class Space:
    def __init__(self, nv, D):
        self.nv, self.D = nv, D
        self.mons = mons(nv, D)
        self.idx = {m: i for i, m in enumerate(self.mons)}
        self.deg = [sum(m) for m in self.mons]
        self.pairs = []
        for i, a in enumerate(self.mons):
            for j, b in enumerate(self.mons):
                if self.deg[i] + self.deg[j] <= D:
                    self.pairs.append((i, j, self.idx[tuple(x + y for x, y in zip(a, b))]))


class Jet:
    __slots__ = ("S", "c")

    def __init__(self, S, c):
        self.S, self.c = S, c

    @staticmethod
    def const(S, v):
        c = [mp.mpf(0)] * len(S.mons)
        c[0] = mp.mpf(v)
        return Jet(S, c)

    @staticmethod
    def var(S, j, v0, h):
        c = [mp.mpf(0)] * len(S.mons)
        c[0] = mp.mpf(v0)
        e = [0] * S.nv
        e[j] = 1
        c[S.idx[tuple(e)]] = mp.mpf(h)
        return Jet(S, c)

    def __add__(self, o):
        if not isinstance(o, Jet):
            c = list(self.c)
            c[0] += o
            return Jet(self.S, c)
        return Jet(self.S, [a + b for a, b in zip(self.c, o.c)])

    __radd__ = __add__

    def __neg__(self):
        return Jet(self.S, [-a for a in self.c])

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, Jet):
            return Jet(self.S, [a * o for a in self.c])
        c = [mp.mpf(0)] * len(self.c)
        A, B = self.c, o.c
        for i, j, t in self.S.pairs:
            if A[i] and B[j]:
                c[t] += A[i] * B[j]
        return Jet(self.S, c)

    __rmul__ = __mul__

    def _series(self, f0, coefs):
        """f(a0 + d) = sum_k coefs[k] d^k (coefs[0] = f(a0)), d = self - a0."""
        d = Jet(self.S, [mp.mpf(0)] + list(self.c[1:]))
        out = Jet.const(self.S, f0)
        p = Jet.const(self.S, 1)
        for k in range(1, self.S.D + 1):
            p = p * d
            out = out + p * coefs[k]
        return out

    def recip(self):
        a0 = self.c[0]
        return self._series(1 / a0, [(-1) ** k / a0 ** (k + 1) for k in range(self.S.D + 1)])

    def __truediv__(self, o):
        return self * o.recip() if isinstance(o, Jet) else self * (1 / mp.mpf(o))

    def sqrt(self):
        a0 = self.c[0]
        co = [mp.sqrt(a0)]
        b = mp.mpf(1)
        for k in range(1, self.S.D + 1):
            b = b * (mp.mpf(1) / 2 - (k - 1)) / k
            co.append(b * a0 ** (mp.mpf(1) / 2 - k))
        return self._series(co[0], co)

    def sincos(self):
        a0 = self.c[0]
        s0, c0 = mp.sin(a0), mp.cos(a0)
        ds = [s0, c0, -s0, -c0]
        dc = [c0, -s0, -c0, s0]
        fs = [ds[k % 4] / mp.factorial(k) for k in range(self.S.D + 1)]
        fc = [dc[k % 4] / mp.factorial(k) for k in range(self.S.D + 1)]
        return self._series(s0, fs), self._series(c0, fc)


def kepler_scalar(v0, v1, lam):
    F = lam + v0 * mp.sin(lam) - v1 * mp.cos(lam)
    for _ in range(200):
        g = F - v0 * mp.sin(F) + v1 * mp.cos(F) - lam
        dg = 1 - v0 * mp.cos(F) - v1 * mp.sin(F)
        st = g / dg
        F -= st
        if abs(st) < mp.mpf(2) ** (-PREC + 8):
            break
    return F


def chart_jets(S, nu, lam, Lam0, xi0, eta0, h, rot=None):
    """Jets of (qx, qy, px, py) at the angle lam; variables (Lam, xi, eta) = centre + M u with
    M = diag(h), or, with rot = (cs, sn) (an exact rotation), the (xi, eta) block R(cs, sn) diag(h1, h2)."""
    Lam = Jet.var(S, 0, Lam0, h[0])
    if rot is None:
        xi = Jet.var(S, 1, xi0, h[1])
        eta = Jet.var(S, 2, eta0, h[2])
    else:
        cs, sn = rot
        xi = Jet.var(S, 1, xi0, h[1] * cs) + Jet.var(S, 2, 0, -h[2] * sn)
        eta = Jet.var(S, 1, eta0, h[1] * sn) + Jet.var(S, 2, 0, h[2] * cs)
    G = (xi * xi + eta * eta) * mp.mpf(0.5)
    K = 1 - G / Lam
    be = ((1 - G / (Lam * 2)) / Lam).sqrt()
    v0, v1 = be * xi, be * eta
    F = Jet.const(S, kepler_scalar(v0.c[0], v1.c[0], lam))
    for _ in range(4):
        sn, cs = F.sincos()
        g = F - v0 * sn + v1 * cs - lam
        dg = 1 - v0 * cs - v1 * sn
        F = F - g / dg
    sn, cs = F.sincos()
    u0, u1 = cs, sn
    J = 1 - v0 * u0 - v1 * u1
    vu = (v0 * u0 + v1 * u1) / (1 + K)
    s = Lam * Lam * (1 / (nu * nu))
    qx = s * (K * u0 - v0 + vu * v0)
    qy = s * (K * u1 - v1 + vu * v1)
    c = (Lam * J).recip() * (nu * nu)
    px = c * (vu * v1 - u1)
    py = c * (u0 - vu * v0)
    return [qx, qy, px, py]


# ---------------------------------------------------------------------------------------------- DFT
def dft_int(vals, N, K):
    """c_k = (1/N) sum_m v_m e^{-2 pi i k m / N}, k = 0..K, from integers at scale 2^FB (exact sums, one
    rounding): returns [(re, im)] at scale 2^FB."""
    cs = [int(mp.nint(mp.cos(2 * mp.pi * m / N) * mp.mpf(2) ** FB)) for m in range(N)]
    sn = [int(mp.nint(mp.sin(2 * mp.pi * m / N) * mp.mpf(2) ** FB)) for m in range(N)]
    out = []
    den = N << FB
    for k in range(K + 1):
        re = im = 0
        for m, v in enumerate(vals):
            if v:
                t = (k * m) % N
                re += v * cs[t]
                im -= v * sn[t]
        out.append(((re + den // 2) // den, (im + den // 2) // den))
    return out


def planet(m, j, centre, h, N, K, rot=None):
    nu = HM.R(m.nu[j])
    S = Space(3, DJ)
    grid = []
    t0 = time.time()
    for k in range(N):
        lam = 2 * mp.pi * k / N
        grid.append(chart_jets(S, nu, lam, centre[0], centre[1], centre[2], h, rot))
    t1 = time.time()
    funcs = {}
    scale = mp.mpf(2) ** FB
    for fi, fname in enumerate(("qx", "qy", "px", "py")):
        per = {}
        for mi, mon in enumerate(S.mons):
            vals = [int(mp.nint(grid[k][fi].c[mi] * scale)) for k in range(N)]
            per[",".join(map(str, mon))] = dft_int(vals, N, K)
        funcs[fname] = per
    t2 = time.time()
    print("planet %d: jets %.1fs, DFT %.1fs" % (j, t1 - t0, t2 - t1), flush=True)
    return dict(mons=[list(x) for x in S.mons], funcs=funcs, N=N, K=K)


def plan_cell_of(path, K):
    """The K-th distinct cell of a rational cover plan (`cover2_plan_lean.py`'s JSON = HD11964.CoverPlan.fitPlan), in
    plan order, as kamx-hd11964's `prod2_hp.plan_cells`: slab, exact c, h (Fractions), frame a, b."""
    with open(path) as fh:
        plan = json.load(fh)
    out, seen = [], set()
    for si, sl in enumerate(plan["slabs"]):
        cands = []
        if sl["disc"] is not None:
            cands.append((sl["disc"]["c"], sl["disc"]["h"], sl["disc"]["a"], sl["disc"]["b"]))
        for w in sl["wedges"]:
            cands.append((w["c"], w["h"], w["frame"][0], w["frame"][1]))
        for c, h, a, b in cands:
            key = (tuple(c), tuple(h), a, b)
            if key in seen:
                continue
            seen.add(key)
            out.append(dict(slab=si, c=[Fr(x) for x in c], h=[Fr(x) for x in h], a=Fr(a), b=Fr(b)))
    return out[K]


def main():
    out = sys.argv[1]
    Kc, Kb = int(opt("Kc", "140")), int(opt("Kb", "20"))
    Nc, Nb = int(opt("Nc", "512")), int(opt("Nb", "64"))
    ec = Fr(opt("ec", "0.6"))
    m = HM.Model(dps=70)
    mp.mp.prec = PREC
    reg_rho, d = [Fr(1, 10 ** 4), Fr(3, 10 ** 3)], Fr(1, 10 ** 3)
    Lhat = [m.Lam(i) for i in range(2)]
    Lc = [Lhat[i] - HM.R(reg_rho[i] + d) for i in range(2)]
    Gc = Lc[0] * (1 - mp.sqrt(1 - HM.R(ec) ** 2))
    xi_c = mp.sqrt(2 * Gc)
    # polydisc radii (normalised u = (x - centre)/h): design section 8, h ~ 0.3 R at e_c = 0.61
    h = dict(Lc=Fr(11, 10 ** 4), Lb=Fr(4, 10 ** 3), xc=Fr(3, 100), ec=Fr(15, 1000), xb=Fr(8, 100), eb=Fr(8, 100))
    for key in h:                                       # --h_xc=3/400 etc. override a radius
        h[key] = Fr(opt("h_" + key, str(h[key])))
    cen_c = (Lc[0], xi_c, mp.mpf(0))
    cen_b = (Lc[1], mp.mpf(0), mp.mpf(0))
    rot = None
    R0 = Fr(opt("R0", "1"))
    plan_cell = None
    if opt("plan", ""):
        # a cell of the fitted cover (HD11964.CoverPlan.fitPlan): centre c, half-widths h, frame (a, b) of
        # (xi_b, eta_b); the data are expanded on the polydisc R0 x the cell (u = R0 v0)
        cq = plan_cell_of(opt("plan", ""), int(opt("cell", "0")))
        plan_cell = dict(index=int(opt("cell", "0")), slab=cq["slab"], c=[str(x) for x in cq["c"]],
                         h=[str(x) for x in cq["h"]], a=str(cq["a"]), b=str(cq["b"]))
        c6, h6 = cq["c"], list(cq["h"])
        for item in [x for x in opt("hscale", "").split(",") if x]:   # --hscale=2:1/2,3:1/2: a refined sub-cell
            j, f_ = item.split(":")
            h6[int(j)] = h6[int(j)] * Fr(f_)
        cen_c = (HM.R(c6[0]), HM.R(c6[2]), HM.R(c6[3]))
        cen_b = (HM.R(c6[1]), HM.R(c6[4]), HM.R(c6[5]))
        h = dict(Lc=h6[0] * R0, Lb=h6[1] * R0, xc=h6[2] * R0, ec=h6[3] * R0, xb=h6[4] * R0, eb=h6[5] * R0)
        assert cq["a"] ** 2 + cq["b"] ** 2 == 1
        if cq["b"] != 0 or cq["a"] != 1:
            rot = (HM.R(cq["a"]), HM.R(cq["b"]))
        hq = [str(x) for x in h6]
    else:
        hq = [str(h[k] / R0) for k in ("Lc", "Lb", "xc", "ec", "xb", "eb")]
    pc = planet(m, 0, cen_c, [HM.R(h["Lc"]), HM.R(h["xc"]), HM.R(h["ec"])], Nc, Kc)
    if opt("rot_b", ""):                                # --rot_b=cs,sn: an exact rational rotation of (xi_b, eta_b)
        cs, sn = (Fr(x) for x in opt("rot_b", "").split(","))
        assert cs * cs + sn * sn == 1, "rot_b must be an exact rotation"
        rot = (HM.R(cs), HM.R(sn))
    pb = planet(m, 1, cen_b, [HM.R(h["Lb"]), HM.R(h["xb"]), HM.R(h["eb"])], Nb, Kb, rot)
    res = dict(FB=FB, DJ=DJ, prec=PREC, ec=str(ec), nu=[str(x) for x in m.nu], mu=str(m.mu),
               centre=dict(Lam=[mp.nstr(x, 30) for x in Lc], xi_c=mp.nstr(xi_c, 30), Gam_c=mp.nstr(Gc, 30)),
               h={k: str(v) for k, v in h.items()}, rot_b=opt("rot_b", ""), c=pc, b=pb,
               R0=str(R0), hq=hq, plan_cell=plan_cell,
               vars=["dLam_c", "dLam_b", "dxi_c", "deta_c", "dxi_b", "deta_b"])
    with open(out, "w") as fh:
        json.dump(res, fh)
    print("wrote", out)


if __name__ == "__main__":
    main()
