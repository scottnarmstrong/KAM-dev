#!/usr/bin/env python3
"""HD11964 phase 2 (HD-RUNG2 M0b): the order-2 program in REAL forward mode, as a float64 majorant mirror (untrusted
tooling; an estimate and the prototype of the producers, no kernel).

Design (HD-RUNG2.md, D1-D8, AUDIT-HD-RUNG2-M0a):
- models on the cell itself (R0 = 1, no slow levels), at real points; a model is a float Taylor x Fourier
  polynomial (degree <= 3 in the 6 cell variables) plus a per-mode majorant on the window and scalars (as
  `tf_order2float.py`);
- derivatives in the 6 CHART coordinates x = (Lam_c, Lam_b, xi_c, eta_c, xi_b, eta_b), folded (D5): the leaves'
  cell-variable derivatives are mapped through M^-T once; brackets then carry no constants;
- forward mode: every function is a bundle {(): value, (j,): d/dx_j, (i, j): d^2/dx_i dx_j} built by the calculus
  rules; the leaves' bundles come from their degree-6 jets (`tf_cell.py --DJ=6 --R0=1`): each derivative's
  polynomial part exact, its remainder the per-mode Taylor tail beyond degree 3 (geometric continuation);
- the inverse with N explicit Neumann majorants and the uniform remainder on every window mode (C1); the masks keep
  mode 0 (C3); the homological solutions by witnesses (candidate by Taylor division, residual / min |k.omega|),
  their derivatives from the differentiated homological equation.

The product counts are recorded by kind: `full` (box x box), `thc` (with a theta-constant factor), so that the
kernel cost can be estimated from the rehearsal's unit costs.
Usage: python3 -I tf_fwd.py CHART6.json OUT.json [--Kc=80] [--Kb=20] [--neumann=8] [--deg2=3] [--planets=0,1]
Run under the 8 GB cap with OMP_NUM_THREADS=1. Apache-2.0.
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as F
from itertools import combinations_with_replacement

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tf_order2float as FF  # noqa: E402

O2M, TS = FF.O2M, FF.TS
M, MONS, IDX, DEG, D = TS.M, TS.MONS, TS.IDX, TS.DEG, TS.D
CMAP, BMAP = TS.CMAP, TS.BMAP
opt = TS.opt
NV = 6
NEUMANN = int(opt("neumann", "8"))
DEG2 = int(opt("deg2", "3"))          # Taylor degree of the second-derivative entries (the rest into the majorant)
PAIRS2 = [p for p in combinations_with_replacement(range(NV), 2)]   # 21 second-derivative keys (i <= j)


def key2(i, j):
    return (i, j) if i <= j else (j, i)


def trunc_deg(G, X, K):
    """A model at Taylor degree <= K: the monomials above K move into the per-mode majorant (|.| summed)."""
    if K >= D or X is None:
        return X
    hi = [m for m in range(M) if DEG[m] > K]
    extra = G.to_window(np.abs(X.A[hi]).sum(axis=0))
    A = X.A.copy()
    A[hi] = 0
    return FF.FTF(X.name, A, X.maj + extra, X.mass, X.tail)


# -------------------------------------------------------------------------------------------------- the runner
class RunB(FF.RunF):
    """`tf_order2float.RunF` with product counting by kind, theta-constant products, the C3 masks and the C1 inverse."""

    def __init__(self, G):
        super().__init__(G, F(1), [F(0)] * 5)
        self.kinds = {}

    def _k(self, kind):
        self.kinds[kind] = self.kinds.get(kind, 0) + 1

    def mul(self, A_, B_, kind="full"):
        self._k(kind)
        return self.mul2(A_, B_, "")

    def zero_model(self):
        return FF.FTF("0", np.zeros((M,) + self.G.box, complex), self.zero())

    def mask(self, A_, Kc, Kb, keep):
        """keep = 'out': (1 - Pi_S) A (mode 0 kept, C3); keep = 'in': Pi_S A (S = sub-box minus 0)."""
        G = self.G
        inS = np.zeros(G.box, bool)
        inS[G.K0 - Kc:G.K0 + Kc + 1, G.K1 - Kb:G.K1 + Kb + 1] = True
        inS[G.K0, G.K1] = False
        inW = np.zeros(G.shape, bool)
        inW[2 * G.K0 - Kc:2 * G.K0 + Kc + 1, 2 * G.K1 - Kb:2 * G.K1 + Kb + 1] = True
        inW[2 * G.K0, 2 * G.K1] = False
        if keep == "out":
            out = np.where(inS[None], 0, A_.A)
            m = np.where(inW, 0.0, A_.maj)
            return FF.FTF("", out, m, A_.mass, A_.tail)
        out = np.where(inS[None], A_.A, 0)
        m = np.where(inW, A_.maj, 0.0)
        return FF.FTF("", out, m, A_.mass, 0.0)

    def inv_neumann(self, Y, E):
        """1/g from the candidate Y and the residual model E = 1 - g Y (C1): Y (1 + E + ... + E^N) majorized per mode,
        the uniform remainder ||Y||_1 (tauE + e1^(N+1)) / (1 - e1) on every window mode."""
        absE = self.absall(E) + E.maj
        e1 = float(absE.sum() + E.mass + E.tail)
        assert e1 < 0.9, "inverse residual %.3g" % e1
        absY = self.absall(Y)
        nY = float(absY.sum())
        acc = self.zero()
        nu = absE.copy()
        ov = 0.0
        for _ in range(NEUMANN):
            c, o = O2M.conv(absY, nu, self.G.shape)
            acc += c
            ov += o
            nu, o2 = O2M.conv(nu, absE, self.G.shape)
            ov += o2 * nY
        # the Neumann remainder and E's scalar part stay an l1 part (sigma; HD-RUNG2 v3), not spread per mode
        sig = nY * ((E.mass + E.tail) / (1 - e1) + e1 ** (NEUMANN + 1) / (1 - e1))
        return FF.FTF("y", Y.A, acc, sig, ov), dict(e1=e1, sigma=sig, nY=nY)


# -------------------------------------------------------------------------------------------------- leaves
def deriv_jet(jet, alpha):
    """d^alpha of a jet {mon3: array}: {mon3': array}."""
    out = {}
    for mon, arr in jet.items():
        c = 1.0
        new = list(mon)
        ok = True
        for v, a in enumerate(alpha):
            for _ in range(a):
                if new[v] == 0:
                    ok = False
                    break
                c *= new[v]
                new[v] -= 1
            if not ok:
                break
        if ok:
            t = tuple(new)
            out[t] = out.get(t, 0) + c * arr
    return out


def jet_model(G, jet, pl, deg_avail):
    """A model from a jet {mon3: 1-D Fourier array over the planet's k >= 0 (conjugate symmetric)}: the degree <= 3
    part as the polynomial, the degree 4..deg_avail part summed per mode plus the geometric continuation."""
    vmap = CMAP if pl == "c" else BMAP
    A = np.zeros((M,) + G.box, complex)
    byd = {}
    for mon, arr in jet.items():
        dg = sum(mon)
        m6 = [0] * NV
        for j, e in zip(vmap, mon):
            m6[j] = e
        if dg <= D:
            k6 = IDX[tuple(m6)]
            for k, v in enumerate(arr):
                for kk, vv in ((k, v), (-k, np.conj(v))) if k else ((0, v),):
                    if pl == "c" and abs(kk) <= G.K0:
                        A[k6, kk + G.K0, G.K1] += vv
                    if pl == "b" and abs(kk) <= G.K1:
                        A[k6, G.K0, kk + G.K1] += vv
        else:
            byd.setdefault(dg, np.zeros(len(arr)))
            byd[dg] += np.abs(arr)
    maj = np.zeros(G.shape)
    flagged = 0
    if byd:
        ds = sorted(byd)
        tot = sum(byd[x] for x in ds)
        if len(ds) >= 2:
            last, prev = byd[ds[-1]], byd[ds[-2]]
            with np.errstate(divide="ignore", invalid="ignore"):
                q = np.where(prev > 0, last / np.where(prev > 0, prev, 1.0), 0.0)
            flagged = int((q > 0.9).sum())
            q = np.minimum(q, 0.9)
            tot = tot + last * q / (1 - q)
        else:
            tot = tot * 2.0
        for k, v in enumerate(tot):
            for kk in ((k, -k) if k else (0,)):
                if pl == "c" and abs(kk) <= 2 * G.K0:
                    maj[kk + 2 * G.K0, 2 * G.K1] += v
                if pl == "b" and abs(kk) <= 2 * G.K1:
                    maj[2 * G.K0, kk + 2 * G.K1] += v
    return FF.FTF("", A, maj), flagged


def leaf_bundles(G, cell, order=2):
    """The leaves' bundles in the chart coordinates (folded): dx = qc_x - qb_x, dy, Px = pc_x + pb_x, Py."""
    FB = cell["FB"]
    DJ = cell["DJ"]
    h = [float(F(x)) for x in cell["hq"]]
    pc = cell["plan_cell"]
    a, b = float(F(pc.get("a", "1"))), float(F(pc.get("b", "0")))
    # cell-variable derivative -> chart derivative: planet c (u0, u2, u3) diagonal; planet b u1 diagonal, (u4, u5)
    # through R(a, b) diag(1/h4, 1/h5): d/dxi_b = a/h4 d4 - b/h5 d5, d/deta_b = b/h4 d4 + a/h5 d5
    Tc = {0: {0: 1 / h[0]}, 2: {1: 1 / h[2]}, 3: {2: 1 / h[3]}}          # chart j -> {own var v: factor}
    Tb = {1: {0: 1 / h[1]}, 4: {1: a / h[4], 2: -b / h[5]}, 5: {1: b / h[4], 2: a / h[5]}}
    out, flagged = {}, 0
    for nm, parts in (("dx", (("c", "qx", 1), ("b", "qx", -1))), ("dy", (("c", "qy", 1), ("b", "qy", -1))),
                      ("Px", (("c", "px", 1), ("b", "px", 1))), ("Py", (("c", "py", 1), ("b", "py", 1)))):
        bund = {}
        for pl, fn, sg in parts:
            data = cell[pl]["funcs"][fn]
            jet = {tuple(int(x) for x in mk.split(",")):
                   np.array([complex(re, im) for re, im in vals]) / 2.0 ** FB * sg for mk, vals in data.items()}
            T = Tc if pl == "c" else Tb
            keys = [()] + [(j,) for j in T] + ([key2(i, j) for i in T for j in T if i <= j] if order >= 2 else [])
            for key in keys:
                comb = {}
                if key == ():
                    comb[(0, 0, 0)] = 1.0
                elif len(key) == 1:
                    for v, fv in T[key[0]].items():
                        al = [0, 0, 0]
                        al[v] = 1
                        comb[tuple(al)] = comb.get(tuple(al), 0) + fv
                else:
                    i, j = key
                    for vi, fi in T[i].items():
                        for vj, fj in T[j].items():
                            al = [0, 0, 0]
                            al[vi] += 1
                            al[vj] += 1
                            comb[tuple(al)] = comb.get(tuple(al), 0) + fi * fj
                dj = {}
                for al, fct in comb.items():
                    for mon, arr in deriv_jet(jet, al).items():
                        dj[mon] = dj.get(mon, 0) + fct * arr
                mdl, fl = jet_model(G, dj, pl, DJ - len(key))
                if len(key) == 2:
                    mdl = trunc_deg(G, mdl, DEG2)
                flagged += fl
                bund[key] = mdl if key not in bund else FF.FTF("", bund[key].A + mdl.A, bund[key].maj + mdl.maj)
        out[nm] = bund
    return out, flagged


# -------------------------------------------------------------------------------------------------- bundle algebra
class Bund:
    def __init__(self, R):
        self.R = R

    def add(self, A, B, ca=1.0, cb=1.0):
        out = {}
        for k in set(A) | set(B):
            x, y = A.get(k), B.get(k)
            if x is not None and ca != 1.0:
                x = self.R.scaleq(x, ca, "")
            if y is not None and cb != 1.0:
                y = self.R.scaleq(y, cb, "")
            out[k] = x if y is None else (y if x is None else self.R.add2(x, y, ""))
        return out

    def scale(self, A, c):
        return {k: self.R.scaleq(v, c, "") for k, v in A.items()}

    def mul(self, A, B, order, kind="full"):
        R = self.R

        def acc(terms, k2=None):
            t = None
            for x, y, c in terms:
                if x is None or y is None:
                    continue
                p = R.mul(x, y, kind if k2 is None or DEG2 >= D else "%s_o2" % kind)
                if c != 1:
                    p = R.scaleq(p, c, "")
                t = p if t is None else R.add2(t, p, "")
            return t
        out = {(): acc([(A.get(()), B.get(()), 1)])}
        if order >= 1:
            for j in range(NV):
                v = acc([(A.get((j,)), B.get(()), 1), (A.get(()), B.get((j,)), 1)])
                if v is not None:
                    out[(j,)] = v
        if order >= 2:
            for (i, j) in PAIRS2:
                terms = [(A.get((i, j)), B.get(()), 1), (A.get(()), B.get((i, j)), 1),
                         (A.get((i,)), B.get((j,)), 1)]
                if i != j:
                    terms.append((A.get((j,)), B.get((i,)), 1))
                v = acc(terms, "o2")
                if v is not None:
                    out[(i, j)] = trunc_deg(R.G, v, DEG2)
        return {k: v for k, v in out.items() if v is not None}

    def ramp(self, A, axis):
        return {k: self.R.ramp(v, axis, "") for k, v in A.items()}

    def mask(self, A, Kc, Kb, keep):
        return {k: self.R.mask(v, Kc, Kb, keep) for k, v in A.items()}

    def trunc(self, A, order):
        return {k: v for k, v in A.items() if len(k) <= order}

    def deriv(self, A, j):
        """The bundle of d/dx_j (one order lower)."""
        out = {}
        if (j,) in A:
            out[()] = A[(j,)]
        for i in range(NV):
            if key2(i, j) in A:
                out[(i,)] = A[key2(i, j)]
        return out

    def bracket(self, A, B, order):
        """{A, B} in chart coordinates to the given order; A, B to order + 1.
        {a, b} = sum_i (D_lam_i a d_Lam_i b - d_Lam_i a D_lam_i b) + (d_xic a d_etac b - d_etac a d_xic b)
                 + (d_xib a d_etab b - d_etab a d_xib b)."""
        R = self.R
        pairs = (("L", 0, 0), ("L", 1, 1), ("S", 2, 3), ("S", 4, 5))

        def first(X, Xr, p):
            kind, i, j = p
            if kind == "L":
                return Xr[i], self.deriv(X, j)
            return self.deriv(X, i), self.deriv(X, j)
        Ar = [self.ramp(A, 0), self.ramp(A, 1)]
        Br = [self.ramp(B, 0), self.ramp(B, 1)]
        tot = None
        for p in pairs:
            a1, a2 = first(A, Ar, p)
            b1, b2 = first(B, Br, p)
            t = self.add(self.mul(a1, b2, order), self.mul(a2, b1, order), 1.0, -1.0)
            tot = t if tot is None else self.add(tot, t)
        return tot


# -------------------------------------------------------------------------------------------------- the program
def pair_bundle(R, Bd, G, cell, L, order):
    sq = {n: Bd.mul(L[n], L[n], order) for n in L}
    r2 = Bd.add(sq["dx"], sq["dy"])
    kin = Bd.add(sq["Px"], sq["Py"])
    del sq
    # value: Newton candidates S ~ sqrt(r2), Y ~ 1/S (as tf_order2float.pair_function), witnesses
    r2v = r2[()]
    N0, N1 = 4 * G.K0 + 4, 4 * G.K1 + 4
    Gr = FF.grid_eval(G, r2v.A, N0, N1)
    a0 = Gr[0]
    co = [np.sqrt(a0)]
    bb = 1.0
    for k in range(1, D + 1):
        bb = bb * (0.5 - (k - 1)) / k
        co.append(bb * a0 ** (0.5 - k))
    Sg = TS.jet_series(Gr, co)
    Yg = TS.jet_series(Sg, [(-1) ** k / Sg[0] ** (k + 1) for k in range(D + 1)])
    S = FF.FTF("S", FF.to_box(G, Sg), R.zero())
    Y = FF.FTF("Y", FF.to_box(G, Yg), R.zero())
    for _ in range(3):
        SY = R.mul(S, Y)
        E = R.scaleq(SY, -1, "")
        E.A[0, G.K0, G.K1] += 1.0
        Yn = R.add2(Y, R.mul(Y, E), "")
        D2 = R.add2(r2v, R.scaleq(R.mul(S, S), -1, ""), "")
        Sn = R.add2(S, R.scaleq(R.mul(Y, D2), 0.5, ""), "")
        S = FF.FTF("S", Sn.A, R.zero())
        Y = FF.FTF("Y", Yn.A, R.zero())
    # S = sqrt(r2): residual E2 = S^2 - r2; sqrt(r2) - S = -E2 / (S + sqrt(r2)) ~ -E2 Y / 2 (majorant 0.55)
    E2 = R.add2(R.mul(S, S), R.scaleq(r2v, -1, ""), "")
    absE2 = R.absall(E2) + E2.maj
    c, o = O2M.conv(absE2, R.absall(Y), G.shape)
    s_tf = FF.FTF("s", S.A, 0.55 * c, 0.55 * (E2.mass + E2.tail) * R.l1(Y), 0.55 * o)
    E1 = R.scaleq(R.mul(s_tf, Y), -1, "")
    E1.A[0, G.K0, G.K1] += 1.0
    y_tf, info = R.inv_neumann(Y, E1)
    Sb = {(): s_tf}
    Yb = {(): y_tf}
    if order >= 1:
        Y2 = R.mul(y_tf, y_tf)
        for j in range(NV):
            if (j,) in r2:
                Sj = R.scaleq(R.mul(y_tf, r2[(j,)]), 0.5, "")       # dS = Y dr2 / 2
                Sb[(j,)] = Sj
                Yb[(j,)] = R.scaleq(R.mul(Y2, Sj), -1, "")          # dY = -Y^2 dS
    K2 = "full_o2" if DEG2 < D else "full"
    if order >= 2:
        for (i, j) in PAIRS2:
            t = None
            if key2(i, j) in r2:
                t = R.scaleq(R.mul(y_tf, r2[key2(i, j)], K2), 0.5, "")
            if (i,) in Yb and (j,) in r2:
                u = R.scaleq(R.mul(Yb[(i,)], r2[(j,)], K2), 0.5, "")
                t = u if t is None else R.add2(t, u, "")
            if t is not None:
                Sb[(i, j)] = t
                # d2Y = -(2 Y dY_j dS_i + Y^2 d2S)
                w = R.scaleq(R.mul(Y2, t, K2), -1, "")
                if (j,) in Yb and (i,) in Sb:
                    w = R.add2(w, R.scaleq(R.mul(R.mul(y_tf, Yb[(j,)], K2), Sb[(i,)], K2), -2, ""), "")
                Sb[(i, j)] = trunc_deg(G, Sb[(i, j)], DEG2)
                Yb[(i, j)] = trunc_deg(G, w, DEG2)
    nu = float(F(cell["nu"][0]))
    f = Bd.add(kin, Yb, 0.5, -nu)
    return f, info


def omega_bundle(G, cell, order):
    """omega_i(Lam_i) = nu_i^3 / Lam_i^3 (theta-constant), Lam_i = c_i + h_i u_i: Taylor (degree 3, exact) in u_i
    with the degree-4 tail; chart derivatives d/dLam_i (folded)."""
    pc = cell["plan_cell"]
    nu = [float(F(x)) for x in cell["nu"]]
    c = [float(F(pc["c"][0])), float(F(pc["c"][1]))]
    h = [float(F(x)) for x in cell["hq"]]
    out = []
    for i in range(2):
        bund = {}
        for dord in range(order + 1):
            # d^dord/dLam^dord of nu^3 Lam^-3 = nu^3 (-3)(-4).. Lam^(-3-dord); Taylor in u_i: Lam = c + h u
            coef_fn = lambda m: nu[i] ** 3 * math.prod(-3 - t for t in range(dord + m)) / math.factorial(m) \
                * c[i] ** (-3 - dord - m) * h[i] ** m
            A = np.zeros((M,) + G.box, complex)
            for m in range(D + 1):
                mon = [0] * NV
                mon[i] = m
                A[IDX[tuple(mon)], G.K0, G.K1] = coef_fn(m)
            maj = np.zeros(G.shape)
            maj[2 * G.K0, 2 * G.K1] = 2 * abs(coef_fn(D + 1))
            key = () if dord == 0 else ((i,) if dord == 1 else (i, i))
            bund[key] = FF.FTF("", A, maj)
        out.append(bund)
    return out


def kdotomega_min(cell, G, Kc, Kb):
    """min over the cell of |k.omega| per mode (omega monotone in Lam: the corners)."""
    pc = cell["plan_cell"]
    nu = [float(F(x)) for x in cell["nu"]]
    c = [float(F(pc["c"][0])), float(F(pc["c"][1]))]
    h = [float(F(x)) for x in cell["hq"]]
    kc = np.arange(-2 * G.K0, 2 * G.K0 + 1)[:, None]
    kb = np.arange(-2 * G.K1, 2 * G.K1 + 1)[None, :]
    best = None
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            w0 = nu[0] ** 3 / (c[0] + s0 * h[0]) ** 3
            w1 = nu[1] ** 3 / (c[1] + s1 * h[1]) ** 3
            v = np.abs(kc * w0 + kb * w1)
            best = v if best is None else np.minimum(best, v)
    inS = (np.abs(kc) <= Kc) & (np.abs(kb) <= Kb) & ~((kc == 0) & (kb == 0))
    return best, inS


def homological(R, G, rhs, om, kw, inS, Kc, Kb):
    """chi = homSol of the theta-masked rhs (on S): candidate by Taylor division per mode, the residual
    E = rhs - (omega . D_lam) chi_c in the model arithmetic, chi - chi_c majorized by |E|_k / min|k.omega| on S."""
    rS = R.mask(rhs, Kc, Kb, "in")
    # candidate: per mode k, rhs_k(u) / (i k.omega(u)), Taylor degree 3 in (u0, u1) by series division
    A = rS.A
    w = [om[0][()].A[:, G.K0, G.K1], om[1][()].A[:, G.K0, G.K1]]          # Taylor coefficients of omega_i
    kcg = np.arange(-G.K0, G.K0 + 1)[:, None] * np.ones(G.box)
    kbg = np.ones(G.box) * np.arange(-G.K1, G.K1 + 1)[None, :]
    # i k.omega(u) per mode: Taylor coefficients (depends on u0, u1 only); series division, vectorized over modes
    dens = {jj: 1j * (kcg * w[0][jj] + kbg * w[1][jj]) for jj in range(M) if w[0][jj] != 0 or w[1][jj] != 0}
    d0 = dens[0]
    ok = np.abs(d0) > 0
    d0s = np.where(ok, d0, 1.0)
    q = np.zeros_like(A)
    for kk in sorted(range(M), key=lambda t: DEG[t]):
        s = A[kk].copy()
        mk = MONS[kk]
        for jj, den in dens.items():
            if jj == 0:
                continue
            rest = tuple(a_ - b_ for a_, b_ in zip(mk, MONS[jj]))
            if min(rest) < 0:
                continue
            s = s - den * q[IDX[rest]]
        q[kk] = np.where(ok, s / d0s, 0)
    chic = FF.FTF("chic", q, R.zero())
    Dchi = R.add2(R.mul(om[0][()], R.ramp(chic, 0, ""), "thc"), R.mul(om[1][()], R.ramp(chic, 1, ""), "thc"), "")
    E = R.add2(rS, R.scaleq(Dchi, -1, ""), "")
    absE = R.absall(E) + E.maj
    maj = np.where(inS, absE / np.where(kw > 0, kw, 1.0), 0.0)
    # E's l1 part (mass, tail) over the smallest divisor on S stays an l1 part (sigma; HD-RUNG2 v3)
    kmin = float(kw[inS].min())
    sig = (E.mass + E.tail) / kmin
    return FF.FTF("chi", chic.A, maj, sig, 0.0), dict(E_l1=float(absE.sum()), kmin=kmin)


def chi_bundle(R, Bd, G, rhsB, om, kw, inS, Kc, Kb, order):
    """The homological solution's bundle: chi from rhs; d_j chi from Pi_S d_j rhs - (d_j omega . D) chi;
    d_ij chi from Pi_S d_ij rhs - d_ij omega . D chi - d_i omega . D d_j chi - d_j omega . D d_i chi."""
    chi, info = homological(R, G, rhsB[()], om, kw, inS, Kc, Kb)
    out = {(): chi}
    dOm = lambda key: [om[i].get(key) for i in range(2)]

    def omD(oms, X):
        t = None
        for i in range(2):
            if oms[i] is None or X is None:
                continue
            p = R.mul(oms[i], R.ramp(X, i, ""), "thc")
            t = p if t is None else R.add2(t, p, "")
        return t
    if order >= 1:
        for j in range(NV):
            r = rhsB.get((j,))
            corr = omD(dOm((j,)), chi)
            if r is None and corr is None:
                continue
            rr = r if corr is None else (R.scaleq(corr, -1, "") if r is None else R.add2(r, R.scaleq(corr, -1, ""), ""))
            out[(j,)], _ = homological(R, G, rr, om, kw, inS, Kc, Kb)
    if order >= 2:
        for (i, j) in PAIRS2:
            r = rhsB.get((i, j))
            corr = None
            for oms, X in ((dOm((i, j)), chi), (dOm((i,)), out.get((j,))), (dOm((j,)), out.get((i,)))):
                c_ = omD(oms, X)
                if c_ is not None:
                    corr = c_ if corr is None else R.add2(corr, c_, "")
            if r is None and corr is None:
                continue
            rr = r if corr is None else (R.scaleq(corr, -1, "") if r is None else R.add2(r, R.scaleq(corr, -1, ""), ""))
            out[(i, j)], _ = homological(R, G, rr, om, kw, inS, Kc, Kb)
            out[(i, j)] = trunc_deg(G, out[(i, j)], DEG2)
    return out, info


DEBUG = "--debug" in sys.argv


def show(R, tag, B):
    if not DEBUG:
        return
    for k in sorted(B, key=lambda t: (len(t), t)):
        X = B[k]
        print("  %-8s %-8s poly %.3e maj %.3e mass %.3e tail %.3e" % (tag, k, float(R.absall(X).sum()),
              float(X.maj.sum()), X.mass, X.tail), flush=True)


def main():
    cell = json.load(open(sys.argv[1]))
    out_path = sys.argv[2]
    assert F(cell.get("R0", "1")) == 1 and cell["DJ"] >= 6, "needs tf_cell.py --R0=1 --DJ=6"
    Kc, Kb = int(opt("Kc", "80")), int(opt("Kb", "20"))
    planets = [int(x) for x in opt("planets", "0,1").split(",")]
    K0, K1 = cell["c"]["K"], cell["b"]["K"]
    Kc, Kb = min(Kc, K0), min(Kb, K1)
    t0 = time.time()
    G = FF.Geo(K0, K1)
    R = RunB(G)
    Bd = Bund(R)
    L, lflag = leaf_bundles(G, cell, 2)
    f, info = pair_bundle(R, Bd, G, cell, L, 2)
    del L
    mu = float(F(cell["mu"]))
    P = Bd.scale(f, mu)
    del f
    show(R, "P", P)
    t1 = time.time()
    print("pair bundle %.0fs, %d entries; %s" % (t1 - t0, len(P), info), flush=True)
    stages = {"pair": dict(R.kinds)}
    om = omega_bundle(G, cell, 2)
    kw, inS = kdotomega_min(cell, G, Kc, Kb)
    chi1, cinfo = chi_bundle(R, Bd, G, P, om, kw, inS, Kc, Kb, 2)
    stages["chi1"] = dict(R.kinds)
    show(R, "chi1", chi1)
    print("  chi info", cinfo, flush=True)
    r1 = Bd.mask(P, Kc, Kb, "out")
    A2 = Bd.add(P, r1, 0.5, 0.5)
    G2 = Bd.bracket(A2, chi1, 1)
    del A2
    stages["G2"] = dict(R.kinds)
    chi2, _ = chi_bundle(R, Bd, G, G2, om, kw, inS, Kc, Kb, 1)
    stages["chi2"] = dict(R.kinds)
    r2 = Bd.mask(Bd.trunc(G2, 0), Kc, Kb, "out")
    show(R, "G2", G2)
    show(R, "chi2", chi2)
    t2 = time.time()
    print("chi1, G2, chi2 %.0fs" % (t2 - t1), flush=True)
    res = {}
    for i in planets:
        nm = "c" if i == 0 else "b"
        Dr1 = Bd.ramp(Bd.trunc(r1, 1), i)
        Dchi1 = Bd.ramp(chi1, i)
        Dchi2 = Bd.ramp(chi2, i)
        T1 = Dr1[()]
        T2 = R.ramp(r2[()], i, "")
        T3 = Bd.bracket(Dr1, chi1, 0)[()]
        T4 = Bd.bracket(Dchi2, P, 0)[()]
        B1 = Bd.bracket(Dchi1, chi1, 1)
        T5 = Bd.bracket(B1, P, 0)[()]
        FL = R.add2(R.add2(Dchi1[()], Dchi2[()], ""), R.scaleq(B1[()], -0.5, ""), "")
        rr = {}
        for key, T_ in (("a1", T1), ("a2", T2), ("a3", T3), ("a4", T4), ("a5", T5), ("FL", FL)):
            b, poly = R.bound(T_, F(1))
            rr[key], rr[key + "_poly"], rr[key + "_rem"] = b, poly, b - poly
        rr["eta"] = rr["a1"] + rr["a2"] + rr["a3"] + rr["a4"] + rr["a5"] / 2
        res[nm] = rr
        stages["planet_" + nm] = dict(R.kinds)
        print(nm, json.dumps({k: float("%.4g" % v) for k, v in rr.items()}), flush=True)
    t3 = time.time()
    summ = dict(cell=cell.get("plan_cell"), K=[K0, K1], S=[Kc, Kb], neumann=NEUMANN, deg2=DEG2, inv=info, chi=cinfo,
                leaf_flagged=lflag, terms=res, products=R.kinds, stages=stages, seconds=dict(pair=t1 - t0, chi=t2 - t1,
                                                                                    terms=t3 - t2))
    json.dump(summ, open(out_path, "w"), indent=1)
    print("products", R.kinds, "done %.0fs" % (t3 - t0), flush=True)


if __name__ == "__main__":
    main()
