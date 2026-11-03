#!/usr/bin/env python3
"""HD11964 phase 2 (HD-LAYER-A-MIRROR): the order-2 identity program of one cell with PER-MODE (majorant) remainders,
design A of `docs/campaign/handoffs/HD-LAYER-PIECES.md` ("Scope"), in the mirror (untrusted tooling; an estimate:
no Lean, no kernel).

The polynomial parts are the bit-exact nodes of `tf_order2.py` (the same blocks, the same program). Every scalar
remainder `r0` is replaced by a majorant: a nonnegative float64 array `maj` on the window modes
(|k_c| <= 2 K0, |k_b| <= 2 K1) with sup_{u in D(1)} |R^_k(u)| <= maj[k], a scalar `mass` (node radii: an l1 mass of
known finite support) and a scalar `tail` (modes beyond the window). The rules (design A):
  product f g    : |f| * maj_g + maj_f * |g| + maj_f * maj_g + sum_{d1 + d2 >= 4} A_d1(f) * A_d2(g)
                   (`*` = convolution, |f| = sum of the absolute coefficient arrays, A_d = those of degree d)
  sum, scale     : sums, |c| multiples (the rounding of a rational constant into `mass`)
  angle d/dlam_i : |k_i| maj (the closed-form ramp of the majorant); mass, tail times the window's max |k_i|
  slow d/du_j    : maj / (1 - s) (Cauchy per mode, the slow levels of `tf_order2.py`)
  tail (1 - Pi_S): maj masked to k not in S (exact)
  pin            : node radii into `mass`
  sqrt, inv      : majorant Neumann bounds: s - S <= 1.1 |E2| * |Y| / 2 (E2 = S^2 - r2), 1/s - Y <= |Y| * |E1| / (1 - |E1|)
  chi1, chi2     : the per-mode Taylor tail (2 x the first dropped degree; chi2 by chi1's per-mode ratio) plus the
                   homological witness  maj(P or G2) restricted to S / |k.omega|  (omega at the centre, / 0.95)
  bound          : the nodes' weighted l1 at s^|m| (exact, `tf_bound` with r = 0) + sum maj + mass + tail.
Leaves: their per-mode Taylor tail (`geo_tail`: the degree-4 part times max(2, 1/(1 - q_k)), q_k = the per-mode
degree-4/degree-3 ratio capped at 0.9; modes above 0.9 are counted) and the producer's Fourier-tail radius.
Usage: python3 -I tf_order2m.py CELL.json GEN.json.gz OUT.json [--P=64] [--s=7/8] [--Kc=80] [--Kb=20]
       [--fwd-slow] (diagnostic: slow derivatives' remainders emulate forward mode, per mode)
       [--zero-Prem] (diagnostic: P's remainder 0) [--order1] (also the order-1 rate {F1, H} = -T1 + {D_i chi1, P})
       (CELL.json from `tf_cell.py --plan --cell --R0=1/s^2`). Run under the 8 GB cap, OMP_NUM_THREADS=1. Apache-2.0.
"""
import gzip
import json
import math
import os
import sys
import time
from fractions import Fraction as F

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tf_order2 as O2  # noqa: E402

TS, TM, JG = O2.TS, O2.TM, O2.JG
M, MONS, IDX, DEG = TS.M, TS.MONS, TS.IDX, TS.DEG
opt = TS.opt
TF = TS.TF
FWD_SLOW = "--fwd-slow" in sys.argv          # diagnostic: emulated forward-mode slow derivatives
ZERO_PREM = "--zero-Prem" in sys.argv        # diagnostic: P's remainder set to 0
ORDER1 = "--order1" in sys.argv              # also the order-1 rate term {D_i chi1, P} (a6; eta1 = a1 + a6)


# -------------------------------------------------------------------------------------------------- arrays
class Grid:
    """The window grid (k0 + 2 K0, k1 + 2 K1) and fast float unpacking of packed box parts."""

    def __init__(self, C):
        self.C = C
        self.K0, self.K1 = (C.Lb.dims[0] - 1) // 2, (C.Lb.dims[1] - 1) // 2
        self.shape = (4 * self.K0 + 1, 4 * self.K1 + 1)
        L = C.Lb
        self.N, self.w, self.S = L.dl(), L.w, L.S
        assert self.w % 8 == 0
        i = np.arange(self.N)
        k0 = L.lo[0] + i // self.S
        k1 = L.lo[1] + i % self.S
        inbox = (i % self.S) < L.dims[1]
        self.sel = np.nonzero(inbox)[0]
        self.r0 = (k0[self.sel] + 2 * self.K0)
        self.r1 = (k1[self.sel] + 2 * self.K1)
        self.off = JG.periodic(self.w, self.N, 2 ** (self.w - 1))
        kc = np.arange(-2 * self.K0, 2 * self.K0 + 1)
        kb = np.arange(-2 * self.K1, 2 * self.K1 + 1)
        self.absk = (np.abs(kc)[:, None] * np.ones(len(kb))[None, :], np.ones(len(kc))[:, None] * np.abs(kb)[None, :])
        self.cache = {}

    def digits(self, Z):
        """The signed slots of a packed part as float64 (value scale 1, i.e. integers), box slots only."""
        if Z == 0:
            return np.zeros(len(self.sel))
        nb = self.w // 8
        y = (Z + self.off).to_bytes(self.N * nb, "little")
        a = np.frombuffer(y, dtype=np.uint8).reshape(self.N, nb)[self.sel]
        lo = a[:, 0:8].copy().view("<u8").reshape(-1)
        hi = a[:, 8:16].copy().view("<u8").reshape(-1)
        pos = (a[:, nb - 1] >> 7) == 1
        v = np.where(pos, hi.astype(np.float64) * 2.0 ** 64 + lo.astype(np.float64),
                     -((~hi).astype(np.float64) * 2.0 ** 64 + (~lo).astype(np.float64) + 1.0))
        return v

    def absnode(self, nd):
        """|coefficient| per mode (value scale 2^-e) of a box node, on the window grid."""
        key = id(nd)
        hit = self.cache.get(key)
        if hit is not None and hit[0] is nd:
            return hit[1]
        out = np.zeros(self.shape)
        if nd.x != (0, 0):
            re = self.digits(nd.x[0])
            im = self.digits(nd.x[1])
            out[self.r0, self.r1] = np.hypot(re, im) * 2.0 ** (-nd.e)
        if len(self.cache) > 400:
            self.cache.clear()
        self.cache[key] = (nd, out)
        return out


def conv(a, b, shape):
    """Linear convolution of two nonnegative window arrays (centred), cropped to the window; returns (cropped, the
    l1 mass outside)."""
    n0, n1 = a.shape[0] + b.shape[0] - 1, a.shape[1] + b.shape[1] - 1
    f0, f1 = 1 << (n0 - 1).bit_length(), 1 << (n1 - 1).bit_length()
    full = np.fft.irfft2(np.fft.rfft2(a, (f0, f1)) * np.fft.rfft2(b, (f0, f1)), (f0, f1))[:n0, :n1]
    full = np.abs(full)
    c0, c1 = (a.shape[0] - 1) // 2 + (b.shape[0] - 1) // 2 - (shape[0] - 1) // 2, \
        (a.shape[1] - 1) // 2 + (b.shape[1] - 1) // 2 - (shape[1] - 1) // 2
    crop = full[c0:c0 + shape[0], c1:c1 + shape[1]]
    return crop.copy(), float(full.sum() - crop.sum())


# -------------------------------------------------------------------------------------------------- the runner
class RunM(O2.Run2):
    """`tf_order2.Run2` with majorants carried beside the exact nodes."""

    def __init__(self, C, bk, st, rhos, G, s):
        super().__init__(C, bk, st, rhos)
        self.G, self.s = G, F(s)

    # -- helpers
    def zero(self):
        return np.zeros(self.G.shape)

    def setm(self, T, maj, mass=0.0, tail=0.0):
        T.maj, T.mass, T.tail = maj, float(mass), float(tail)
        return T

    def A(self, T):
        """The absolute coefficient arrays by degree (cached on the model)."""
        if getattr(T, "_A", None) is None:
            arr = [self.zero() for _ in range(4)]
            for k in range(M):
                nd = T.nodes[k]
                if nd.x != (0, 0):
                    arr[DEG[k]] += self.G.absnode(nd)
            T._A = arr
        return T._A

    def absall(self, T):
        a = self.A(T)
        return a[0] + a[1] + a[2] + a[3]

    def l1(self, T):
        return float(self.absall(T).sum() + T.maj.sum() + T.mass + T.tail)

    def radii(self, T):
        return sum(float(F(nd.r, 2 ** self.C.P)) for nd in T.nodes)

    # -- blocks
    def mul2(self, A_, B_, name):
        out = super().mul2(A_, B_, name)
        G = self.G
        aA, aB = self.absall(A_), self.absall(B_)
        maj = self.zero()
        outside = 0.0
        for x, y in ((aA, B_.maj), (A_.maj, aB), (A_.maj, B_.maj)):
            if x.any() and y.any():
                c, o = conv(x, y, G.shape)
                maj += c
                outside += o
        dA, dB = self.A(A_), self.A(B_)
        for d1 in range(4):
            for d2 in range(4):
                if d1 + d2 >= 4 and dA[d1].any() and dB[d2].any():
                    c, o = conv(dA[d1], dB[d2], G.shape)
                    maj += c
                    outside += o
        nA, nB = self.l1(A_), self.l1(B_)
        mass = A_.mass * nB + nA * B_.mass + self.radii(out)
        tail = A_.tail * nB + nA * B_.tail + outside
        return self.setm(out, maj, mass, tail)

    def add2(self, A_, B_, name):
        out = super().add2(A_, B_, name)
        return self.setm(out, A_.maj + B_.maj, A_.mass + B_.mass + self.radii(out), A_.tail + B_.tail)

    def neg(self, A_, name):
        out = super().neg(A_, name)
        return self.setm(out, A_.maj.copy(), A_.mass + self.radii(out), A_.tail)

    def scaleq(self, A_, c, name):
        out = super().scaleq(A_, c, name)
        P = self.C.P
        z = round(F(c) * 2 ** P)
        zc = abs(z) / 2.0 ** P
        err = float(abs(F(c) - F(z, 2 ** P))) * self.l1(A_)
        return self.setm(out, A_.maj * zc, A_.mass * zc + err + self.radii(out), A_.tail * zc)

    def pin(self, A_, name):
        out = super().pin(A_, name)
        return self.setm(out, A_.maj.copy(), A_.mass + self.radii(A_), A_.tail)

    def ramp(self, A_, axis, name):
        out = super().ramp(A_, axis, name)
        km = 2 * (self.G.K0 if axis == 0 else self.G.K1)
        return self.setm(out, A_.maj * self.G.absk[axis], A_.mass * km, A_.tail * 2 * km)

    def dU(self, A_, j, s, name):
        out = super().dU(A_, j, s, name)
        f = 1.0 / (1.0 - float(s))
        if FWD_SLOW:
            # diagnostic: forward-mode slow derivatives, emulated per mode: the derivative's remainder is the
            # input's per-mode relative remainder times the derivative's own per-mode size, times (D + 2)
            absA, absD = self.absall(A_), self.absall(out)
            with np.errstate(divide="ignore", invalid="ignore"):
                rel = np.where(absA > 0, A_.maj / np.where(absA > 0, absA, 1.0), 0.0)
            mj = (TS.D + 2) * rel * absD
            mj = np.where(absA > 0, mj, A_.maj * f)          # modes with no polynomial part: Cauchy
            return self.setm(out, mj, A_.mass * f + self.radii(out), A_.tail * f)
        return self.setm(out, A_.maj * f, A_.mass * f + self.radii(out), A_.tail * f)

    def rescale(self, A_, s, name):
        out = super().rescale(A_, s, name)
        return self.setm(out, A_.maj.copy(), A_.mass + self.radii(out), A_.tail)

    def tail(self, A_, Kc, Kb, name):
        out = super().tail(A_, Kc, Kb, name)
        G = self.G
        m = A_.maj.copy()
        m[2 * G.K0 - Kc:2 * G.K0 + Kc + 1, 2 * G.K1 - Kb:2 * G.K1 + Kb + 1] = 0.0
        return self.setm(out, m, A_.mass, A_.tail)

    def bound(self, A_, s):
        C = self.C
        poly = float(F(TM.tf_bound(C, DEG, A_.nodes, 0, s), 2 ** C.P))
        return poly + float(A_.maj.sum()) + A_.mass + A_.tail, poly


# -------------------------------------------------------------------------------------------------- the inputs
def geo_tail(d4, d3):
    """The per-mode Taylor tail beyond degree 3 from the degree-4 and degree-3 parts: d4 max(2, 1/(1 - q)),
    q = d4/d3 capped at 0.9 (a mode whose ratio exceeds 0.9 is flagged by the caller)."""
    with np.errstate(divide="ignore", invalid="ignore"):
        q = np.where(d3 > 0, d4 / np.where(d3 > 0, d3, 1.0), 0.0)
    fac = np.maximum(2.0, 1.0 / (1.0 - np.minimum(q, 0.9)))
    return d4 * fac, int((q > 0.9).sum())


def leaf_majorants(G, cell, R1):
    """The leaves' majorants: per mode, the Taylor tail beyond degree 3 (`geo_tail` of the chart jets' degree-4 and
    degree-3 parts, on the planet's axis); the producer's Fourier-tail radius stays in the nodes' radii (`mass`)."""
    FB = cell["FB"]
    spec = dict(dx=(("c", "qx"), ("b", "qx")), dy=(("c", "qy"), ("b", "qy")),
                Px=(("c", "px"), ("b", "px")), Py=(("c", "py"), ("b", "py")))
    out, flagged = {}, 0
    for name, parts in spec.items():
        m = np.zeros(G.shape)
        for pl, fn in parts:
            P = cell[pl]
            dd = {3: np.zeros(G.shape), 4: np.zeros(G.shape)}
            for mon in P["mons"]:
                dg = sum(mon)
                if dg not in (3, 4):
                    continue
                for k, (re, im) in enumerate(P["funcs"][fn][",".join(map(str, mon))]):
                    a = math.hypot(re, im) / 2 ** FB
                    for kk in ((k,) if k == 0 else (k, -k)):
                        if pl == "c" and abs(kk) <= 2 * G.K0:
                            dd[dg][kk + 2 * G.K0, 2 * G.K1] += a
                        if pl == "b" and abs(kk) <= 2 * G.K1:
                            dd[dg][2 * G.K0, kk + 2 * G.K1] += a
            t, fl = geo_tail(dd[4], dd[3])
            m += t
            flagged += fl
        out[name] = m
    out["_flagged"] = flagged
    return out


def slice_majorant(R, L, T, cands, lmaj, nu_z):
    """The pair function's majorant through the slice's structure (the same nodes as `tf_slice.slice_run`)."""
    P = R.C.P
    for nm in ("dx", "dy", "Px", "Py"):
        R.setm(L[nm], lmaj[nm], R.radii(L[nm]), 0.0)
    S, Y = cands
    R.setm(S, R.zero())
    R.setm(Y, R.zero())

    def mulm(A_, B_, out):
        """Attach the product majorant to an existing product model `out` (nodes already computed)."""
        G = R.G
        aA, aB = R.absall(A_), R.absall(B_)
        maj = R.zero()
        outside = 0.0
        for x, y in ((aA, B_.maj), (A_.maj, aB), (A_.maj, B_.maj)):
            if x.any() and y.any():
                c, o = conv(x, y, G.shape)
                maj += c
                outside += o
        dA, dB = R.A(A_), R.A(B_)
        for d1 in range(4):
            for d2 in range(4):
                if d1 + d2 >= 4 and dA[d1].any() and dB[d2].any():
                    c, o = conv(dA[d1], dB[d2], G.shape)
                    maj += c
                    outside += o
        nA, nB = R.l1(A_), R.l1(B_)
        return R.setm(out, maj, A_.mass * nB + nA * B_.mass + R.radii(out), A_.tail * nB + nA * B_.tail + outside)

    for o, a in (("dx2", "dx"), ("dy2", "dy"), ("Px2", "Px"), ("Py2", "Py")):
        mulm(L[a], L[a], T[o])
    R.setm(T["r2"], T["dx2"].maj + T["dy2"].maj, T["dx2"].mass + T["dy2"].mass + R.radii(T["r2"]),
           T["dx2"].tail + T["dy2"].tail)
    R.setm(T["kin"], T["Px2"].maj + T["Py2"].maj, T["Px2"].mass + T["Py2"].mass + R.radii(T["kin"]),
           T["Px2"].tail + T["Py2"].tail)
    mulm(S, S, T["SS"])
    E2 = T["E2"]
    R.setm(E2, T["SS"].maj + T["r2"].maj, T["SS"].mass + T["r2"].mass + R.radii(E2), T["SS"].tail + T["r2"].tail)
    # sqrt: s - S = -E2 / (s + S) ~ -E2 Y / 2: the majorant 1.1 |E2| * |Y| / 2
    absE2 = R.absall(E2) + E2.maj
    c, o = conv(absE2, R.absall(Y), R.G.shape)
    s_tf = T["s"]
    R.setm(s_tf, 0.55 * c, 0.55 * (E2.mass + E2.tail) * R.l1(Y), 0.55 * o)
    s_tf._A = None
    mulm(s_tf, Y, T["SYp"])
    E1 = T["E1"]
    R.setm(E1, T["SYp"].maj.copy(), T["SYp"].mass + R.radii(E1), T["SYp"].tail)
    # inv: 1/s - Y = Y E1 / (1 - E1): the majorant |Y| * |E1| / (1 - |E1|)
    nE1 = R.l1(E1)
    assert nE1 < 0.9, "inv residual %.3g" % nE1
    absE1 = R.absall(E1) + E1.maj
    c, o = conv(R.absall(Y), absE1, R.G.shape)
    y_tf = T["y"]
    R.setm(y_tf, c / (1 - nE1), (E1.mass + E1.tail) * R.l1(Y) / (1 - nE1), o / (1 - nE1))
    kh, ny = T["kinh"], T["nuy"]
    zh, zn = 2 ** (P - 1) / 2.0 ** P, abs(nu_z) / 2.0 ** P
    R.setm(kh, T["kin"].maj * zh, T["kin"].mass * zh + R.radii(kh), T["kin"].tail * zh)
    R.setm(ny, y_tf.maj * zn, y_tf.mass * zn + R.radii(ny), y_tf.tail * zn)
    f = T["f"]
    return R.setm(f, kh.maj + ny.maj, kh.mass + ny.mass + R.radii(f), kh.tail + ny.tail)


def gen_majorants(G, path, R0, Kc, Kb):
    """Per-mode Taylor tails of chi1 (2 x its degree-4 part) and of chi2 (its degree-3 part times chi1's per-mode
    degree-4/degree-3 ratio, / (1 - ratio)), on the window grid, in v0 = u / R0."""
    with gzip.open(path, "rt") as fh:
        res = json.load(fh)
    OUTB = res["OUTB"]

    def bydeg(name, d):
        m = np.zeros(G.shape)
        for mk, ent in res[name].items():
            mon = tuple(int(x) for x in mk.split(","))
            if sum(mon) != d:
                continue
            fac = float(F(R0) ** d) / 2.0 ** OUTB
            for kk, (re, im) in ent.items():
                kc, kb = map(int, kk.split(","))
                a = math.hypot(re, im) * fac
                for (p, q) in ((kc, kb), (-kc, -kb)):
                    if abs(p) <= 2 * G.K0 and abs(q) <= 2 * G.K1:
                        m[p + 2 * G.K0, q + 2 * G.K1] += a
                if kc == 0 and kb == 0:
                    m[2 * G.K0, 2 * G.K1] -= a
        return m

    c4, c3 = bydeg("chi1", 4), bydeg("chi1", 3)
    t1, fl = geo_tail(c4, c3)
    with np.errstate(divide="ignore", invalid="ignore"):
        q = np.where(c3 > 0, np.minimum(c4 / np.where(c3 > 0, c3, 1.0), 0.9), 0.5)
    t2 = bydeg("chi2", 3) * np.maximum(2.0 * q, q / (1 - q))
    return t1, t2, fl


def witness(G, maj, omega, Kc, Kb):
    """The homological witness on S: maj restricted to S, divided by |k.omega| (omega at the centre, / 0.95)."""
    kc = np.arange(-2 * G.K0, 2 * G.K0 + 1)[:, None]
    kb = np.arange(-2 * G.K1, 2 * G.K1 + 1)[None, :]
    kw = np.abs(kc * omega[0] + kb * omega[1]) * 0.95
    inS = (np.abs(kc) <= Kc) & (np.abs(kb) <= Kb) & ~((kc == 0) & (kb == 0))
    out = np.where(inS, maj / np.where(kw > 0, kw, 1.0), 0.0)
    return out, float(kw[inS].min() / 0.95)


# -------------------------------------------------------------------------------------------------- the program
def program(R, Pm, X1, X2, x2tail, consts, s, Kc, Kb, planets, omega):
    out = {}
    G = R.G
    P0 = R.pin(Pm, "P")
    # chi1's witness part from P's majorant
    w1, kwmin = witness(G, P0.maj, omega, Kc, Kb)
    X1.maj = X1.maj + w1
    r1 = R.tail(P0, Kc, Kb, "r1")
    A2 = R.add2(R.scaleq(P0, F(1, 2), "Ph"), R.scaleq(r1, F(1, 2), "r1h"), "PmS")
    dX1, dP, dA2 = R.ders(X1, s, "X1"), R.ders(P0, s, "P"), R.ders(A2, s, "A2")
    lev1 = consts(1)
    G2 = R.bracket(dA2, dX1, lev1, "G2")
    # chi2's witness part from G2's majorant (G2 lives at level 1: its majorant bounds G2 on D(s); conservative)
    w2, _ = witness(G, G2.maj + 0.0, omega, Kc, Kb)
    X2.maj = x2tail + w2
    G2p = R.pin(G2, "G2p")
    r2 = R.tail(G2p, Kc, Kb, "r2")
    P1 = R.rescale(P0, s, "P1")
    dP1 = R.ders(R.pin(P1, "P1p"), s, "P1")
    for i in planets:
        nm = "c" if i == 0 else "b"
        D1 = R.ramp(X1, i, "D%sX1" % nm)
        D2 = R.ramp(X2, i, "D%sX2" % nm)
        Dr1 = R.ramp(r1, i, "D%sr1" % nm)
        dD1, dD2, dDr1 = R.ders(D1, s, "D%sX1" % nm), R.ders(D2, s, "D%sX2" % nm), R.ders(Dr1, s, "D%sr1" % nm)
        B1 = R.bracket(dD1, dX1, lev1, "B1%s" % nm)
        T3 = R.bracket(dDr1, dX1, lev1, "T3%s" % nm)
        T4 = R.bracket(dD2, dP, lev1, "T4%s" % nm)
        O1 = R.bracket(dD1, dP, lev1, "O1%s" % nm) if ORDER1 else None   # the order-1 rate: {F1, H} = -T1 + {D_i chi1, P}
        T2 = R.ramp(r2, i, "T2%s" % nm)
        T5 = R.bracket(R.ders(R.pin(B1, "B1%sp" % nm), s, "B1%s" % nm), dP1, consts(2), "T5%s" % nm)
        D1r, D2r = R.rescale(D1, s, "D%sX1r" % nm), R.rescale(D2, s, "D%sX2r" % nm)
        FL = R.add2(R.add2(D1r, D2r, "D12%s" % nm), R.scaleq(B1, F(-1, 2), "B1h%s" % nm), "FL%s" % nm)
        s2 = F(s) ** 2
        res = {}
        for key, T_, sc in (("a1", Dr1, s2), ("a2", T2, F(s)), ("a3", T3, F(s)), ("a4", T4, F(s)),
                            ("a5", T5, F(1)), ("FL", FL, F(s))):
            b, poly = R.bound(T_, sc)
            res[key] = b
            res[key + "_poly"] = poly
            res[key + "_rem"] = b - poly
        res["eta"] = res["a1"] + res["a2"] + res["a3"] + res["a4"] + res["a5"] / 2
        if O1 is not None:
            b6, p6 = R.bound(O1, F(s))
            res["a6"], res["a6_poly"], res["a6_rem"] = b6, p6, b6 - p6
            res["eta1"] = res["a1"] + b6                    # the order-1 rate bound (F1 = Lam + D_i chi1)
        out[nm] = res
        print(nm, json.dumps({k: float("%.4g" % v) for k, v in res.items()}), flush=True)
    out["min_k_omega_S"] = kwmin
    return out


def main():
    cell = json.load(open(sys.argv[1]))
    gen_path, out_path = sys.argv[2], sys.argv[3]
    P, Q = int(opt("P", "64")), int(opt("Q", "20"))
    s = F(opt("s", "7/8"))
    R0 = 1 / s ** 2
    assert F(cell.get("R0", "1")) == R0
    Kc, Kb = int(opt("Kc", "80")), int(opt("Kb", "20"))
    planets = [int(x) for x in opt("planets", "0,1").split(",")]
    rho, ww = F(opt("rho", "1/1000")), F(opt("w", "1007/1000"))
    rhos = [rho * (4 - k) / 4 for k in range(4)] + [F(0)]
    K0, K1 = cell["c"]["K"], cell["b"]["K"]
    LB, WP = int(opt("lb", "70")), int(opt("width", "224"))
    t0 = time.time()
    C = TM.Ctx(ww, WP, K0, K1, P, Q)
    st = dict(lb=0, aW=0, aB=0, smax=P)
    bk = JG.Book(lb=LB, aW=2 ** (WP - 60), aB=2 ** (WP - 60), smax=P, ls=WP - 58, lsb=WP - 58, off=C.off, w=WP,
                 P=P, q=Q)
    L = TS.leaves(C, cell, P)
    for tf in L.values():
        for nd in tf.nodes:
            if nd.x != (0, 0):
                nd.A = 2 ** LB
    nu_z = round(F(cell["nu"][0]) * 2 ** P)
    R1, T = TS.slice_run(C, bk, st, L, K0, K1, int(opt("newton", "3")), nu_z)
    t1 = time.time()
    G = Grid(C)
    R = RunM(C, bk, st, rhos, G, s)
    lm = leaf_majorants(G, cell, R1)
    leaf_flagged = lm["_flagged"]
    print("leaf modes with a degree ratio above 0.9: %d" % leaf_flagged, flush=True)
    f = slice_majorant(R, L, T, R1.cands, lm, nu_z)
    print("slice %.0fs; f: poly l1 %.3g, majorant %.3g, mass %.3g, tail %.3g (scalar r_f %.3g)" % (
        t1 - t0, R.absall(f).sum(), f.maj.sum(), f.mass, f.tail, float(F(f.r0, 2 ** P))), flush=True)
    del L, T, R1, lm                                     # free the slice's models (only f is used below)
    G.cache.clear()
    mu = F(cell["mu"])
    O2.KMAX[0], O2.KMAX[1] = K0, K1                    # generator modes beyond the box are dropped (debug sizes only)
    R.tag(f, 0, 0)
    Pm = R.tag(R.scaleq(f, mu, "Pmu"), 0, 0)
    if ZERO_PREM:
        Pm.maj, Pm.mass, Pm.tail = np.zeros(G.shape), 0.0, 0.0
    g1, _, res = O2.load_gen(gen_path, "chi1", P, R0, TS.D)
    g2, _, _ = O2.load_gen(gen_path, "chi2", P, R0, TS.D)
    t1m, t2m, gfl = gen_majorants(G, gen_path, R0, Kc, Kb)
    hgen = [F(x) for x in res["cell"]["h"]]
    hcel = [F(x) for x in cell["hq"]]
    fj = [hcel[j] / hgen[j] for j in range(6)]
    if any(f_ != 1 for f_ in fj):
        # a refined sub-cell with the same centre: u_gen = f u_cell, the coefficient of u^m times prod f_j^m_j
        for g in (g1, g2):
            for mon in list(g):
                fac = 1
                for j in range(6):
                    fac *= fj[j] ** mon[j]
                g[mon] = {k: (round(F(v[0]) * fac), round(F(v[1]) * fac)) for k, v in g[mon].items()}
        degmax = max(f_ for f_ in fj)
        t1m = t1m * float(degmax) ** 4                   # the dropped degree scales as f^4 (the largest f)
        t2m = t2m * float(degmax) ** 3
        print("generators rescaled to the sub-cell: f = %s" % [str(x) for x in fj], flush=True)
    print("chi1 modes with a degree ratio above 0.9: %d" % gfl, flush=True)
    X1 = R.setm(R.tag(O2.gen_model(C, bk, g1, "X1", 0), 0, 0), t1m)
    X2 = R.setm(R.tag(O2.gen_model(C, bk, g2, "X2", 0), 0, 0), np.zeros(G.shape))
    hc = [F(x) for x in cell["hq"]]
    pc = cell["plan_cell"]["c"]
    nu = [F(x) for x in cell["nu"]]
    Lam = [F(pc[0]), F(pc[1])]
    omega = [float(nu[0] ** 3 / Lam[0] ** 3), float(nu[1] ** 3 / Lam[1] ** 3)]

    def consts(level):
        f_ = R0 * s ** (level - 1)
        return [1 / (f_ * hc[0]), 1 / (f_ * hc[1]), 1 / (f_ * f_ * hc[2] * hc[3]), 1 / (f_ * f_ * hc[4] * hc[5])]

    terms = program(R, Pm, X1, X2, t2m, consts, s, Kc, Kb, planets, omega)
    t2 = time.time()
    summ = dict(cell=cell.get("plan_cell"), K=[K0, K1], P=P, s=str(s), R0=str(R0), omega=omega,
                inputs=dict(f_poly_l1=float(R.absall(f).sum()), f_maj=float(f.maj.sum()), f_mass=f.mass,
                            f_tail=f.tail, f_scalar_r=float(F(f.r0, 2 ** P)),
                            chi1_taylor_tail=float(t1m.sum()), chi2_taylor_tail=float(t2m.sum()),
                            P_maj=float(Pm.maj.sum()), leaf_flagged=leaf_flagged, chi1_flagged=gfl),
                terms=terms, slice_s=t1 - t0, program_s=t2 - t1, counts=R.count)
    json.dump(summ, open(out_path, "w"), indent=1)
    print(json.dumps(summ, indent=1))


if __name__ == "__main__":
    main()
