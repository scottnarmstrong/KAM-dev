#!/usr/bin/env python3
"""HD11964 phase 2: the order-2 generators chi1, chi2 of the Lean F at high precision (untrusted, Apache-2.0).

The generators of `prod2.py` (the Lean identity `chartRate_approxIntegral₂`; see that file for the formulas), on
kamx-hd-layer's worst cell (`tf_cell.py`: centre, radii h, normalised variables u = (x - centre)/h in the order
(dLam_c, dLam_b, dxi_c, deta_c, dxi_b, deta_b)), computed in fixed point with Python integers at scale 2^FB:

  1. the charts of c and b on their angle grids, as Taylor jets (degree DJ in the planet's three variables), in
     mpmath at PREC bits, rounded to 2^-FB;
  2. P = mu f, f = |p_c + p_b|^2/2 - nu_c nu_b |q_c - q_b|^(-1/2 x 2), on the N1 x N2 grid as 6-variable jets of
     degree DJ (integer jet arithmetic; the constant terms of the series by exact integer division and isqrt);
  3. its Fourier coefficients by an EXACT sliced DFT: the integer data and the integer twiddles (cos, sin at
     2^-TB, mpmath) are cut into SB-bit slices whose products and sums are exact in float64 (BLAS), and the slice
     products are recombined in integers;
  4. chi1 = Pi_S P / (i k.omega(Lam)) mode by mode, 1/(k.omega(Lam_0 + h u)) as an exact Taylor series in
     (u_Lam_c, u_Lam_b) (mpmath);
  5. G2 = {P - 1/2 Pi_S P, chi1} on the grid (the four canonical pairs; slow derivatives exact on the jets, angle
     derivatives by exact inverse DFTs), its exact DFT, and chi2 = Pi_S G2 / (i k.omega(Lam));
  6. the tails r1 = (1 - Pi_S) P, r2 = (1 - Pi_S) G2 and the l1 bounds of D_i r1, D_i r2 (terms T1, T2).

Accuracy: every stored value is a 2^-FB fixed-point number; the DFT, products and series are exact up to one
rounding per operation (|error| <= a few units of 2^-FB) except the aliasing of the grid (below 2^-128 of the
function for the default grid at e_c = 0.6, estimated) and the Taylor truncation at degree DJ (exact for the
coefficients kept: the jets are truncated polynomials of the exact functions).

Output (gzipped JSON, see `--out`): the cell, the mode set S, the monomials, and for chi1 (degree DJ) and chi2
(degree DJ - 1) the coefficients c[m][(k_c, k_b)] of  chi(lam, u) = sum_m u^m sum_k c[m][k] e^{i(k_c lam_c +
k_b lam_b)}  for every k in S with k_b >= 0 (the rest by c[-k] = conj c[k]), as integer pairs (re, im) at scale
2^OUTB (OUTB >= 128). Also the float64 cross-check against `prod2.py`'s construction on the same grid.

Cells of the fitted cover (HD11964-PROD-ROT): with --plan=PLAN.json --cell=K (the exact rational plan of
`cover2_plan_lean.py`, = `HD11964.CoverPlan.fitPlan`; K indexes its distinct cells, --list-cells prints them) the
centre, half-widths and frame are the cell's, and planet b's slow pair is the affine cell map
(xi_b, eta_b) = (c_4, c_5) + Rot(a, b) diag(h_4, h_5) (u_r, u_t), as `HD11964.Cover.AffineCell.map` and
`tf_cell.py --rot_b`: every coefficient is one of u^m in the cell variables. The rotation is symplectic with
determinant 1, so the bracket keeps its form in (u_r, u_t). The grid is `cover2_fit`'s (`gate.grid_for`) unless
--N1/--N2 are given. --box keeps the centre and h but drops the rotation (the comparison run); --compare=ROT,BOX
checks the two, coefficient by coefficient, through the exact substitution.

The reduced-mass observable (HD11964-PROD-G, --obs): the observable bridge
(`KAM.Application.LambdaDrift.stoppedDrift_of_approxIntegrals_obs`, `HD11964.noCrossing_of_regionBounds_obs_analytic`)
drives the first exit by G_i = keplerAction (redMass nu mu) (Psi w) i, redMass nu mu i = nu_i / sqrt(1 + mu nu_i), and
needs lo_i <= F_i - G_i <= hi_i on the region R(d + eps).  With --obs the producer also computes, per planet:
  7. G_i - Lam_i on planet i's angle grid from the chart jets (mpmath, PREC bits) with the frozen definitions at
     nu' (E' = |p|^2/(2 nu') - nu'/|q|, a' = -nu'/(2 E'), G = nu' sqrt(a')), its exact 1-D DFT (degree DJ);
     checks: keplerAction(nu)(chart) = Lam and the closed form at u = 0;
  8. F_i - Lam_i = D_i chi1 + D_i chi2 - 1/2 {D_i chi1, chi1} (`prod2.Prod2.run2`) on the grid to degree DJ - 1
     (second angle derivatives of chi1 by exact inverse DFTs, the bracket on the jets) and its exact DFT;
  9. F_i - G_i coefficient-wise, and the l1 range bounds of F - Lam, G - Lam, F - G in the form of
     `cover2_obs`/`cover2.summary`: [c0 - s, c0 + s], s = l1(degree <= 3) - |c0| + rem, at 2^-FB rounded outward
     (lo, hi at 2^-OUTB). The remainder is estimated: 2 x degree-4 l1 for G - Lam (degree DJ = 4), the geometric
     continuation beyond degree 3 for F - Lam and F - G (degree DJ - 1 = 3; the float run carries degree 4 there).
  Output: the block `obs` (ranges per planet, the coefficients of G_i - Lam_i for the layer, the checks).
  `prodg_summary.py` compares with `cover2_obs.py`'s float records.

Usage: python3 -I prod2_hp.py --out=FILE.json.gz [--N1=448] [--N2=72] [--Kc=80] [--Kb=20] [--DJ=4] [--FB=184]
       [--OUTB=160] [--check]          (--check: the float64 cross-check)
       python3 -I prod2_hp.py --out=FILE.json.gz --plan=PLAN.json --cell=K [--box] [--check] [--obs] [...]
       python3 -I prod2_hp.py --plan=PLAN.json --list-cells
       python3 -I prod2_hp.py --compare=ROT.json.gz,BOX.json.gz --out=SUMMARY.json
Reading: `load_box(path, "chi1", P=128)` expands a generator to the full box at 2^P, keyed as `tf_slice.py`'s nodes.
Run under the 8 GB cap.
"""
import gzip
import json
import math
import os
import sys
import time

import mpmath as mp
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hd11964_model as HM  # noqa: E402

H_CELL = [HM.Fr(11, 10 ** 4), HM.Fr(4, 10 ** 3), HM.Fr(3, 100), HM.Fr(15, 1000), HM.Fr(8, 100), HM.Fr(8, 100)]
CMAP, BMAP = (0, 2, 3), (1, 4, 5)


def opt(name, default):
    return next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--%s=" % name)), default)


# ------------------------------------------------------------------------------------------------- monomials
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
        self._pairs = {}

    def M(self, d):
        return sum(1 for g in self.deg if g <= d)

    def pairs(self, d):
        if d not in self._pairs:
            out = []
            Md = self.M(d)
            for i in range(Md):
                for j in range(Md):
                    if self.deg[i] + self.deg[j] <= d:
                        out.append((i, j, self.idx[tuple(x + y for x, y in zip(self.mons[i], self.mons[j]))]))
            self._pairs[d] = out
        return self._pairs[d]


# ------------------------------------------------------------------------------------- mpmath jets (charts)
class MJ:
    __slots__ = ("S", "c")

    def __init__(self, S, c):
        self.S, self.c = S, c

    @staticmethod
    def const(S, v):
        c = [mp.mpf(0)] * len(S.mons)
        c[0] = mp.mpf(v)
        return MJ(S, c)

    @staticmethod
    def var(S, j, v0, h):
        J = MJ.const(S, v0)
        e = [0] * S.nv
        e[j] = 1
        J.c[S.idx[tuple(e)]] = mp.mpf(h)
        return J

    def __add__(self, o):
        if isinstance(o, MJ):
            return MJ(self.S, [a + b for a, b in zip(self.c, o.c)])
        c = list(self.c)
        c[0] += o
        return MJ(self.S, c)

    __radd__ = __add__

    def __neg__(self):
        return MJ(self.S, [-a for a in self.c])

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, MJ):
            return MJ(self.S, [a * o for a in self.c])
        c = [mp.mpf(0)] * len(self.c)
        for i, j, t in self.S.pairs(self.S.D):
            if self.c[i] and o.c[j]:
                c[t] += self.c[i] * o.c[j]
        return MJ(self.S, c)

    __rmul__ = __mul__

    def series(self, coefs):
        d = MJ(self.S, [mp.mpf(0)] + list(self.c[1:]))
        out, p = MJ.const(self.S, coefs[0]), MJ.const(self.S, 1)
        for k in range(1, self.S.D + 1):
            p = p * d
            out = out + p * coefs[k]
        return out

    def recip(self):
        a0 = self.c[0]
        return self.series([(-1) ** k / a0 ** (k + 1) for k in range(self.S.D + 1)])

    def __truediv__(self, o):
        return self * o.recip() if isinstance(o, MJ) else self * (1 / mp.mpf(o))

    def sqrt(self):
        a0 = self.c[0]
        return self.series([mp.binomial(mp.mpf(1) / 2, k) * a0 ** (mp.mpf(1) / 2 - k) for k in range(self.S.D + 1)])

    def sincos(self):
        a0 = self.c[0]
        s0, c0 = mp.sin(a0), mp.cos(a0)
        ds, dc = [s0, c0, -s0, -c0], [c0, -s0, -c0, s0]
        return (self.series([ds[k % 4] / mp.factorial(k) for k in range(self.S.D + 1)]),
                self.series([dc[k % 4] / mp.factorial(k) for k in range(self.S.D + 1)]))


def chart(S, nu, lam, L0, x0, e0, h, rot=None):
    """q, p of one planet at the angle lam (LP's chart, as `normal_form.chart_planet`), jets in its 3 variables.
    With rot = (a, b) (an exact rotation, a^2 + b^2 = 1) the slow pair is the affine cell map of the fitted cover
    (`HD11964.Cover.AffineCell.map`, `tf_cell.py --rot_b`): xi = x0 + a h1 u1 - b h2 u2, eta = e0 + b h1 u1 + a h2 u2."""
    Lam = MJ.var(S, 0, L0, h[0])
    if rot is None:
        xi, eta = MJ.var(S, 1, x0, h[1]), MJ.var(S, 2, e0, h[2])
    else:
        a, b = rot
        xi = MJ.var(S, 1, x0, a * h[1]) + MJ.var(S, 2, 0, -b * h[2])
        eta = MJ.var(S, 1, e0, b * h[1]) + MJ.var(S, 2, 0, a * h[2])
    G = (xi * xi + eta * eta) * mp.mpf(0.5)
    K = 1 - G / Lam
    be = ((1 - G / (Lam * 2)) / Lam).sqrt()
    v0, v1 = be * xi, be * eta
    a, b = v0.c[0], v1.c[0]
    F = lam + a * mp.sin(lam) - b * mp.cos(lam)
    for _ in range(300):
        st = (F - a * mp.sin(F) + b * mp.cos(F) - lam) / (1 - a * mp.cos(F) - b * mp.sin(F))
        F -= st
        if abs(st) < mp.mpf(2) ** (-mp.mp.prec + 6):
            break
    F = MJ.const(S, F)
    for _ in range(S.D + 1):
        sn, cs = F.sincos()
        F = F - (F - v0 * sn + v1 * cs - lam) / (1 - v0 * cs - v1 * sn)
    sn, cs = F.sincos()
    J = 1 - v0 * cs - v1 * sn
    vu = (v0 * cs + v1 * sn) / (1 + K)
    s = Lam * Lam * (1 / (nu * nu))
    q0, q1 = s * (K * cs - v0 + vu * v0), s * (K * sn - v1 + vu * v1)
    c = (Lam * J).recip() * (nu * nu)
    return [q0, q1, c * (vu * v1 - sn), c * (cs - vu * v0)]


# --------------------------------------------------------------------------------- fixed-point grid jets
FB = int(opt("FB", "184"))
ONE = 1 << FB


def fx(x):
    """mpf -> fixed point int."""
    return int(mp.nint(x * mp.mpf(2) ** FB))


def oarr(shape, fill=0):
    a = np.empty(shape, dtype=object)
    a.fill(fill)
    return a


class FJ:
    """6-variable jet: list of object arrays (ints at 2^FB), broadcastable onto the grid."""
    __slots__ = ("S", "c", "deg")

    def __init__(self, S, c, deg):
        self.S, self.c, self.deg = S, c, deg

    def __add__(self, o):
        d = min(self.deg, o.deg)
        return FJ(self.S, [a + b for a, b in zip(self.c[: self.S.M(d)], o.c[: self.S.M(d)])], d)

    def __sub__(self, o):
        d = min(self.deg, o.deg)
        return FJ(self.S, [a - b for a, b in zip(self.c[: self.S.M(d)], o.c[: self.S.M(d)])], d)

    def __neg__(self):
        return FJ(self.S, [-a for a in self.c], self.deg)

    def mul(self, o, d=None):
        d = min(self.deg, o.deg) if d is None else min(d, self.deg, o.deg)
        acc = [None] * self.S.M(d)
        for i, j, t in self.S.pairs(d):
            p = self.c[i] * o.c[j]
            acc[t] = p if acc[t] is None else acc[t] + p
        return FJ(self.S, [(a + (ONE >> 1)) >> FB if a is not None else 0 for a in acc], d)

    def smul(self, z, sh=FB):
        """(z / 2^sh) * self, z an int."""
        half = 1 << (sh - 1) if sh > 0 else 0
        return FJ(self.S, [(a * z + half) >> sh for a in self.c], self.deg)

    def trunc(self, d):
        return FJ(self.S, self.c[: self.S.M(d)], min(d, self.deg))

    def du(self, v):
        """d/du_v (normalised variable): exponent times the shifted coefficient; loses one degree."""
        nd = self.deg - 1
        out = [0] * self.S.M(nd)
        for i, mon in enumerate(self.S.mons[: self.S.M(self.deg)]):
            if mon[v] and sum(mon) - 1 <= nd:
                e = list(mon)
                e[v] -= 1
                out[self.S.idx[tuple(e)]] = self.c[i] * mon[v]
        return FJ(self.S, out, nd)

    def series(self, coefs):
        """sum_k coefs[k] d^k, d = self - constant term; coefs[k] fixed-point (arrays or ints)."""
        d = FJ(self.S, [0] + list(self.c[1:]), self.deg)
        out = [0] * self.S.M(self.deg)
        out[0] = coefs[0]
        out = FJ(self.S, out, self.deg)
        p = None
        for k in range(1, self.deg + 1):
            p = d if p is None else p.mul(d)
            term = FJ(self.S, [(a * coefs[k] + (ONE >> 1)) >> FB for a in p.c], p.deg)
            out = out + term
        return out


def vec_isqrt(a):
    return np.vectorize(math.isqrt, otypes=[object])(a)


def embed(jets3, S6, vmap, axis, n1, n2):
    """3-variable chart jets (lists over the angle grid of MJ) -> FJ with arrays of shape (n1, 1) or (1, n2)."""
    S3 = jets3[0].S
    shape = (n1, 1) if axis == 0 else (1, n2)
    c = [0] * S6.M(S3.D)
    for i, mon in enumerate(S3.mons):
        e = [0] * 6
        for v, k in enumerate(mon):
            e[vmap[v]] += k
        arr = oarr(shape)
        flat = arr.reshape(-1)
        for g, J in enumerate(jets3):
            flat[g] = fx(J.c[i])
        c[S6.idx[tuple(e)]] = arr
    return FJ(S6, c, S3.D)


# -------------------------------------------------------------------------------------- the exact DFT
SB = int(opt("SB", "21"))


def slices(X, L):
    """X (object ints) ~ sum_s Xs * 2^(e - SB (s+1)); returns e and the float64 slices (|Xs| <= 2^(SB-1))."""
    mx = int(np.max(np.abs(X))) if X.size else 0
    e = max(mx.bit_length() + 1, SB)
    R = X.copy()
    out = []
    for s in range(L):
        sh = e - SB * (s + 1)
        if sh > 0:
            Xs = (R + (1 << (sh - 1))) >> sh
            R = R - (Xs << sh)
        else:
            Xs = R << (-sh)
            R = R * 0
        out.append(Xs.astype(np.float64))
        if sh <= 0:
            break
    return e, out


def topbits(X):
    mx = int(np.max(np.abs(X))) if X.size else 0
    return max(mx.bit_length() + 1, SB)


def matmul_exact(A, B, out_shift, guard=24):
    """(A @ B) >> out_shift for object-int matrices.  The slices of A and B are SB-bit integers in float64 whose
    products summed over the inner dimension are below 2^53 (exact in BLAS); every slice pair whose contribution can
    exceed 2^-guard units of the result is kept, so the result is exact up to a few units (plus the rounding)."""
    n = A.shape[1]
    lg = int(math.ceil(math.log2(max(n, 2))))
    assert 2 * (SB - 1) + lg < 53, "slice bits too large for the inner dimension"
    eA0, eB0 = topbits(A), topbits(B)
    L = max(2, int(math.ceil((eA0 + eB0 + lg - out_shift + guard + 2) / SB)))
    eA, As = slices(A, L)
    eB, Bs = slices(B, L)
    acc = None
    for dsum in range(len(As) + len(Bs) - 1):
        sh = eA + eB - SB * (dsum + 2) - out_shift
        if sh + 2 * SB + lg < -guard:
            break
        Dd = None
        for t in range(len(As)):
            s = dsum - t
            if 0 <= s < len(Bs):
                prod = As[t] @ Bs[s]
                Dd = prod if Dd is None else Dd + prod
        if Dd is None:
            continue
        Di = np.rint(Dd).astype(np.int64).astype(object)
        term = Di << sh if sh >= 0 else (Di + (1 << (-sh - 1))) >> (-sh)
        acc = term if acc is None else acc + term
    return acc


class DFT:
    """Exact 2-D DFT on the N1 x N2 grid (forward to the half plane k_b >= 0; inverse to real values)."""

    def __init__(self, N1, N2, TB=None):
        self.N1, self.N2 = N1, N2
        self.TB = FB if TB is None else TB
        sc = mp.mpf(2) ** self.TB
        self.c1 = [int(mp.nint(mp.cos(2 * mp.pi * r / N1) * sc)) for r in range(N1)]
        self.s1 = [int(mp.nint(mp.sin(2 * mp.pi * r / N1) * sc)) for r in range(N1)]
        self.c2 = [int(mp.nint(mp.cos(2 * mp.pi * r / N2) * sc)) for r in range(N2)]
        self.s2 = [int(mp.nint(mp.sin(2 * mp.pi * r / N2) * sc)) for r in range(N2)]
        self.K2h = N2 // 2 + 1

    def tw1(self, ks, ms):
        C = oarr((len(ks), len(ms)))
        S = oarr((len(ks), len(ms)))
        for a, k in enumerate(ks):
            for b, m in enumerate(ms):
                r = (k * m) % self.N1
                C[a, b], S[a, b] = self.c1[r], self.s1[r]
        return C, S

    def tw2(self, ks, ms, w=None):
        C = oarr((len(ks), len(ms)))
        S = oarr((len(ks), len(ms)))
        for a, k in enumerate(ks):
            for b, m in enumerate(ms):
                r = (k * m) % self.N2
                f = 1 if w is None else w[a]
                C[a, b], S[a, b] = self.c2[r] * f, self.s2[r] * f
        return C, S

    def forward(self, X, kcs):
        """X: object array (M, N1, N2) at 2^FB -> (re, im) arrays (M, len(kcs), K2h) at 2^FB."""
        M, N1, N2 = X.shape
        K2 = self.K2h
        C2, S2 = self.tw2(range(K2), range(N2))
        X2 = X.reshape(M * N1, N2)
        Y = matmul_exact(X2, np.concatenate([C2.T, S2.T], axis=1), self.TB)
        Yre = Y[:, :K2].reshape(M, N1, K2)
        Yim = (-Y[:, K2:]).reshape(M, N1, K2)
        del Y
        C1, S1 = self.tw1(list(kcs), range(N1))
        Yre2 = np.transpose(Yre, (1, 0, 2)).reshape(N1, M * K2)
        Yim2 = np.transpose(Yim, (1, 0, 2)).reshape(N1, M * K2)
        cols = M * K2
        Z = matmul_exact(np.concatenate([C1, S1], axis=0), np.concatenate([Yre2, Yim2], axis=1), self.TB)
        nk = len(kcs)
        Zre = Z[:nk, :cols] + Z[nk:, cols:]
        Zim = Z[:nk, cols:] - Z[nk:, :cols]
        den = N1 * N2
        Zre = (Zre + den // 2) // den
        Zim = (Zim + den // 2) // den
        sh = (len(kcs), M, self.K2h)
        return (np.transpose(Zre.reshape(sh), (1, 0, 2)), np.transpose(Zim.reshape(sh), (1, 0, 2)))

    def inverse(self, Cre, Cim, kcs, kb_max, w0):
        """Coefficients (M, len(kcs), kb_max + 1) (k_b >= 0 half plane, real function) -> grid (M, N1, N2).
        w0 = 1 when the k_b = 0 column holds both signs of k_c, 2 when it holds k_c > 0 only."""
        M = Cre.shape[0]
        N1, N2 = self.N1, self.N2
        CT1, ST1 = self.tw1(list(kcs), range(N1))          # (K, N1): cos(2 pi k m / N1)
        K2 = kb_max + 1
        cols = M * K2
        A_re = np.transpose(Cre, (1, 0, 2)).reshape(len(kcs), cols)
        A_im = np.transpose(Cim, (1, 0, 2)).reshape(len(kcs), cols)
        Y = matmul_exact(np.concatenate([CT1.T, ST1.T], axis=0), np.concatenate([A_re, A_im], axis=1), self.TB)
        Yre = Y[:N1, :cols] - Y[N1:, cols:]
        Yim = Y[:N1, cols:] + Y[N1:, :cols]
        del Y
        w = [w0] + [2] * kb_max
        C2, S2 = self.tw2(range(K2), range(N2), w)           # (K2, N2), weights folded in
        Yre = np.transpose(Yre.reshape(N1, M, K2), (1, 0, 2)).reshape(M * N1, K2)
        Yim = np.transpose(Yim.reshape(N1, M, K2), (1, 0, 2)).reshape(M * N1, K2)
        X = matmul_exact(np.concatenate([Yre, Yim], axis=1), np.concatenate([C2, -S2], axis=0), self.TB)
        return X.reshape(M, N1, N2)


# ------------------------------------------------------------------------------------------ the producer
def omega_inv_jets(S6, nu, Lc, Kc, Kb, kcs, kbs, DJ, hL=None):
    """For every (k_c, k_b) in the box: the Taylor coefficients of 1/(k.omega(Lam_c + h_c u_c, Lam_b + h_b u_b))
    in (u_Lam_c, u_Lam_b), degree DJ, fixed point; returns dict (a, b) -> object array (len(kcs), len(kbs))."""
    if hL is None:
        hL = [HM.R(H_CELL[0]), HM.R(H_CELL[1])]
    out = {}
    pairs2 = [(a, b) for a in range(DJ + 1) for b in range(DJ + 1 - a)]
    for (a, b) in pairs2:
        out[(a, b)] = oarr((len(kcs), len(kbs)))
    # omega_j(L) = nu^3 / L^3 ; Taylor of omega_j in u_j: om_j[m] = nu^3 C(-3, m) L^(-3-m) h^m
    om = []
    for j in range(2):
        om.append([nu[j] ** 3 * mp.binomial(-3, m) * Lc[j] ** (-3 - m) * hL[j] ** m for m in range(DJ + 1)])
    for ia, kc in enumerate(kcs):
        for ib, kb in enumerate(kbs):
            if kc == 0 and kb == 0:
                continue
            # s(u) = kc om_c(u_c) + kb om_b(u_b): bivariate polynomial; its reciprocal by series in (u_c, u_b)
            s = {(m, 0): kc * om[0][m] for m in range(DJ + 1)}
            for m in range(1, DJ + 1):
                s[(0, m)] = kb * om[1][m]
            s[(0, 0)] = kc * om[0][0] + kb * om[1][0]
            s0 = s[(0, 0)]
            dlt = {k: v / s0 for k, v in s.items() if k != (0, 0)}
            # 1/s = (1/s0) sum_n (-dlt)^n
            res = {(0, 0): mp.mpf(1)}
            pw = {(0, 0): mp.mpf(1)}
            for n in range(1, DJ + 1):
                new = {}
                for (p1, q1), v1 in pw.items():
                    for (p2, q2), v2 in dlt.items():
                        if p1 + p2 + q1 + q2 <= DJ:
                            new[(p1 + p2, q1 + q2)] = new.get((p1 + p2, q1 + q2), 0) - v1 * v2
                pw = new
                for k, v in pw.items():
                    res[k] = res.get(k, 0) + v
            for k in pairs2:
                out[k][ia, ib] = fx(res.get(k, 0) / s0)
    return out


def solve_hom(S6, Rre, Rim, inv, kcs, kbs, DJ_out):
    """chi_k(u) = R_k(u) / (i s_k(u)) on the box (k in S): jets in the 6 variables times the 2-variable series
    of 1/s in (u_Lam_c, u_Lam_b); returns (re, im) object arrays (M, K1, K2)."""
    M = S6.M(DJ_out)
    out_re = [oarr((len(kcs), len(kbs))) for _ in range(M)]
    out_im = [oarr((len(kcs), len(kbs))) for _ in range(M)]
    for t in range(M):
        out_re[t][...] = 0
        out_im[t][...] = 0
    for i, mon in enumerate(S6.mons[: S6.M(DJ_out)]):
        for (a, b), arr in inv.items():
            e = list(mon)
            e[0] += a
            e[1] += b
            if sum(e) > DJ_out:
                continue
            t = S6.idx[tuple(e)]
            # (re + i im) / (i s) = (im - i re) / s
            out_re[t] = out_re[t] + ((Rim[i] * arr + (ONE >> 1)) >> FB)
            out_im[t] = out_im[t] - ((Rre[i] * arr + (ONE >> 1)) >> FB)
    return np.array(out_re), np.array(out_im)


# ------------------------------------------------------------------------- the reduced-mass observable G (PROD-G)
def reduced_action_grid(S3, jets, nu_i, nur_i, L0, hL):
    """G_i - Lam_i on planet i's angle grid from its chart jets (mpmath, PREC bits), with the frozen definitions at
    nu' = redMass nu mu = nu / sqrt(1 + mu nu):  E' = |p|^2/(2 nu') - nu'/|q|,  a' = -nu'/(2 E'),  G = nu' sqrt(a')
    (`keplerEnergy`, `keplerAxis`, `keplerAction` at `redMass nu mu`).  Returns the (M3, N) fixed-point array, the
    largest coefficient of keplerAction(nu)(chart) - Lam (LP's chart has the heliocentric action Lam: ~0), and the
    largest deviation of the constant term from the closed form Lam (1/sqrt((1 + k)(1 - k (2a/r - 1))) - 1),
    k = mu nu, a = Lam^2/nu^2, at u = 0 (`keplerAction_redMass_eq_div_sqrt`)."""
    Lam = MJ.var(S3, 0, L0, hL)
    rows, chart_err, closed_err = [], mp.mpf(0), mp.mpf(0)
    kk = (nu_i / nur_i) ** 2 - 1                     # = mu nu
    a = L0 ** 2 / nu_i ** 2
    for J in jets:
        q0, q1, p0, p1 = J
        P2 = p0 * p0 + p1 * p1
        rinv = (q0 * q0 + q1 * q1).sqrt().recip()

        def action(m):
            E = P2 * (1 / (2 * m)) - rinv * m
            return (E.recip() * (-m / 2)).sqrt() * m

        g = action(nur_i) - Lam
        chart_err = max(chart_err, max(abs(x) for x in (action(nu_i) - Lam).c))
        r = 1 / rinv.c[0]
        closed = L0 * (1 / mp.sqrt((1 + kk) * (1 - kk * (2 * a / r - 1))) - 1)
        closed_err = max(closed_err, abs(g.c[0] - closed))
        rows.append([fx(x) for x in g.c])
    return np.array(rows, dtype=object).T.copy(), chart_err, closed_err


def dft1(X, N, guard=32):
    """Exact 1-D DFT of real data X (M, N) at 2^FB: (re, im) (M, N//2 + 1) at 2^FB, c_k = (1/N) sum_g x_g
    e^{-2 pi i k g / N} (integer twiddles at 2^(FB + guard), one rounding)."""
    TB = FB + guard
    sc = mp.mpf(2) ** TB
    cr = [int(mp.nint(mp.cos(2 * mp.pi * r / N) * sc)) for r in range(N)]
    sr = [int(mp.nint(mp.sin(2 * mp.pi * r / N) * sc)) for r in range(N)]
    K = N // 2 + 1
    C, S = oarr((N, K)), oarr((N, K))
    for g in range(N):
        for k in range(K):
            C[g, k], S[g, k] = cr[(k * g) % N], sr[(k * g) % N]
    den = N << TB
    re = (X.dot(C) + den // 2) // den
    im = (-X.dot(S) + den // 2) // den
    return re, im


def isqrt_up(x):
    r = math.isqrt(x)
    return r if r * r == x else r + 1


def range_from(deg_l1, c0, deg):
    l1 = sum(deg_l1[: 4])
    if deg >= 4:
        rem, kind = 2 * deg_l1[4], "2 x degree-4 l1"
    else:
        d2, d3 = deg_l1[2], deg_l1[3]
        if d3 >= d2:
            rem, kind = None, "geometric continuation: q >= 1"
        else:
            num, den = 2 * d3 * d3, d2 - d3            # 2 d3 q/(1 - q), q = d3/d2
            rem, kind = -(-num // den), "geometric continuation beyond degree 3 (x2)"
    if rem is None:
        return dict(lo=None, hi=None, l1=l1, rem=None, rem_kind=kind, c0=c0, deg_l1=deg_l1)
    spread = l1 - abs(c0) + rem
    return dict(lo=c0 - spread, hi=c0 + spread, l1=l1, rem=rem, rem_kind=kind, c0=c0, deg_l1=deg_l1)



def grid_array(J, N1, N2):
    return np.array([np.broadcast_to(np.asarray(a, dtype=object), (N1, N2)).copy() if isinstance(a, np.ndarray)
                     else np.full((N1, N2), a, dtype=object) for a in J.c])


def l1_by_degree(Cre, Cim, degs, mult):
    """sum over the entries of mult x |c| (|c| rounded up at 2^FB), grouped by the monomial degree (first axis)."""
    mod = np.vectorize(isqrt_up, otypes=[object])(Cre * Cre + Cim * Cim)
    per_mon = (mod * mult).reshape(mod.shape[0], -1).sum(axis=1)
    out = [0] * (max(degs) + 1)
    for t, d in enumerate(degs):
        out[d] += int(per_mon[t])
    return out


def observable_ranges(S6, S3, FL, GmL3, chi2re, chi2im, kcS, kbS, kfull, dft, inv_grid, ramp, fj, N1, N2, DJ, OUTB,
                      nur, obs_chk):
    """Per planet: F_i - Lam_i (degree DJ - 1, the exact DFT of its grid values: D_i chi1 - 1/2 {D_i chi1, chi1}
    from the main pass plus D_i chi2), G_i - Lam_i (degree DJ, planet i's 1-D coefficients) and F_i - G_i (degree
    DJ - 1, coefficient-wise difference); the l1 range bounds of each (`range_from`), and G_i - Lam_i's coefficients
    for the layer."""
    M3 = S6.M(DJ - 1)
    K2h = dft.K2h
    multb = np.array([1 if (b == 0 or (N2 % 2 == 0 and b == N2 // 2)) else 2 for b in range(K2h)], dtype=object)
    mult2 = multb.reshape(1, 1, -1)
    degs6 = S6.deg[:M3]
    sh = FB - OUTB
    a0 = kfull.index(0)

    def out_range(r):
        if r["lo"] is None:
            return dict(r, lo=None, hi=None)
        return dict(lo=r["lo"] >> sh, hi=-((-r["hi"]) >> sh), scale="2^-%d" % OUTB,
                    lo_float=r["lo"] / 2.0 ** FB, hi_float=r["hi"] / 2.0 ** FB, c0=r["c0"] / 2.0 ** FB,
                    l1=r["l1"] / 2.0 ** FB, rem=r["rem"] / 2.0 ** FB, rem_kind=r["rem_kind"],
                    deg_l1=[x / 2.0 ** FB for x in r["deg_l1"]])

    res = dict(nu_red=[mp.nstr(x, 50) for x in nur], nu_red_def="redMass nu mu i = nu_i / sqrt(1 + mu nu_i)",
               G="keplerAction (redMass nu mu) (Psi w) i = nu' sqrt(-nu'/(2 E')), E' = |p|^2/(2 nu') - nu'/|q|",
               F="Lam_i + D_i chi1 + D_i chi2 - 1/2 {D_i chi1, chi1} (approxIntegral2 (castAdd i) chi1 chi2)",
               range="[c0 - s, c0 + s], s = l1(deg <= 3) - |c0| + rem (cover2.summary); rem estimated", planets={})
    for i, name in enumerate(("c", "b")):
        D2 = fj(inv_grid(*ramp(chi2re[:M3], chi2im[:M3], kcS if i == 0 else kbS, i), DJ - 1), DJ - 1)
        Fg = grid_array(FL[i] + D2, N1, N2)
        del D2
        Fre, Fim = dft.forward(Fg, kfull)                     # (M3, N1 (kfull), K2h), 2^FB
        del Fg
        rF = range_from(l1_by_degree(Fre, Fim, degs6, mult2), int(Fre[0, a0, 0]), DJ - 1)
        # G - Lam (1-D, planet i's angle), S3 monomials of degree <= DJ
        gre, gim = GmL3[i]
        N = N1 if i == 0 else N2
        K = N // 2 + 1
        m1 = np.array([1 if (k == 0 or (N % 2 == 0 and k == N // 2)) else 2 for k in range(K)],
                      dtype=object).reshape(1, -1)
        rG = range_from(l1_by_degree(gre, gim, S3.deg, m1), int(gre[0, 0]), DJ)
        # F - G = (F - Lam) - (G - Lam): G - Lam at (k_c, 0) (c) or (0, k_b) (b), monomials of degree <= DJ - 1
        vmap = CMAP if i == 0 else BMAP
        Hre, Him = Fre.copy(), Fim.copy()
        del Fre, Fim
        for t3, mon3 in enumerate(S3.mons):
            if sum(mon3) > DJ - 1:
                continue
            e = [0] * 6
            for v, ex in zip(vmap, mon3):
                e[v] = ex
            t = S6.idx[tuple(e)]
            for k in range(K):
                re, im = gre[t3, k], gim[t3, k]
                if i == 1:
                    Hre[t, a0, k] -= re
                    Him[t, a0, k] -= im
                    continue
                if k == N // 2 and N % 2 == 0:
                    a = kfull.index(-k)
                    Hre[t, a, 0] -= re
                    Him[t, a, 0] -= im
                    continue
                a = kfull.index(k)
                Hre[t, a, 0] -= re
                Him[t, a, 0] -= im
                if k > 0:
                    a = kfull.index(-k)
                    Hre[t, a, 0] -= re
                    Him[t, a, 0] += im
        rFG = range_from(l1_by_degree(Hre, Him, degs6, mult2), int(Hre[0, a0, 0]), DJ - 1)
        del Hre, Him
        coef = {}
        for t3, mon3 in enumerate(S3.mons):
            ent = {}
            for k in range(K):
                re = (int(gre[t3, k]) + (1 << (sh - 1))) >> sh
                im = (int(gim[t3, k]) + (1 << (sh - 1))) >> sh
                if re or im:
                    ent[str(k)] = [re, im]
            coef[",".join(map(str, mon3))] = ent
        res["planets"][name] = dict(
            FmL=out_range(rF), GmL=out_range(rG), FmG=out_range(rFG), checks=obs_chk[i],
            GmL_coef=dict(vars=["u_Lam_%s" % name] + (["u_xi_c", "u_eta_c"] if i == 0 else ["u_r", "u_t"]),
                          convention="G_i - Lam_i = sum_m u^m sum_{k >= 0} c[m][k] e^{i k lam_i} + conj (k > 0), "
                                     "fixed point 2^-%d" % OUTB, degree=DJ, grid=N, coef=coef))
        print("planet %s: F-L %s  G-L %s  F-G %s" % (name, ["%.4g" % x for x in (rF["lo"] / 2.0 ** FB,
              rF["hi"] / 2.0 ** FB)], ["%.4g" % x for x in (rG["lo"] / 2.0 ** FB, rG["hi"] / 2.0 ** FB)],
              ["%.4g" % x for x in (rFG["lo"] / 2.0 ** FB, rFG["hi"] / 2.0 ** FB)]), flush=True)
    return res


def main():
    if opt("compare", ""):
        rot_path, box_path = opt("compare", "").split(",")
        compare(rot_path, box_path, opt("out", ""))
        return
    if "--list-cells" in sys.argv:
        for K, cq in enumerate(plan_cells(opt("plan", ""))):
            print(K, "slab", cq["slab"], "frame %.1f deg" % math.degrees(math.atan2(cq["b"], cq["a"])),
                  "xi_c %.4f" % float(cq["c"][2]), "(xi_b, eta_b) = (%.4f, %.4f)" % (float(cq["c"][4]), float(cq["c"][5])),
                  "h_r %.4f h_t %.4f" % (float(cq["h"][4]), float(cq["h"][5])))
        return
    out_path = opt("out", "prod2_hp.json.gz")
    Kc, Kb = int(opt("Kc", "80")), int(opt("Kb", "20"))
    DJ = int(opt("DJ", "4"))
    OUTB = int(opt("OUTB", "160"))
    ec = mp.mpf(opt("ec", "0.6"))
    mp.mp.prec = int(opt("PREC", "256"))
    m = HM.Model(dps=80)
    mp.mp.prec = int(opt("PREC", "256"))
    nu = [HM.R(x) for x in m.nu]
    mu = HM.R(m.mu)
    plan = opt("plan", "")
    cellq = None
    if plan:
        # a cell of the fitted cover (exact rationals of `cover2_plan_lean.py`'s plan = `HD11964.Cover.fitPlan`)
        cellq = plan_cells(plan)[int(opt("cell", "0"))]
        Lc = [HM.R(cellq["c"][0]), HM.R(cellq["c"][1])]
        xi_c, eta_c = HM.R(cellq["c"][2]), HM.R(cellq["c"][3])
        cb = (HM.R(cellq["c"][4]), HM.R(cellq["c"][5]))
        hq = cellq["h"]
        rot = None if "--box" in sys.argv else (HM.R(cellq["a"]), HM.R(cellq["b"]))
        N1d, N2d = plan_grid(cellq, m)
    else:
        rho, d = [HM.Fr(1, 10 ** 4), HM.Fr(3, 10 ** 3)], HM.Fr(1, 10 ** 3)
        Lc = [m.Lam(i) - HM.R(rho[i] + d) for i in range(2)]
        Gc = Lc[0] * (1 - mp.sqrt(1 - ec ** 2))
        xi_c, eta_c = mp.sqrt(2 * Gc), mp.mpf(0)
        cb, hq, rot = (mp.mpf(0), mp.mpf(0)), H_CELL, None
        N1d, N2d = 448, 72
    N1, N2 = int(opt("N1", str(N1d))), int(opt("N2", str(N2d)))
    h = [HM.R(x) for x in hq]
    print("cell", "plan %s #%s" % (plan, opt("cell", "0")) if plan else "box (tf_cell.py)", "rot", rot is not None,
          "grid", N1, N2, flush=True)
    t0 = time.time()
    S3 = Space(3, DJ)
    S6 = Space(6, DJ)
    jc = [chart(S3, nu[0], 2 * mp.pi * g / N1, Lc[0], xi_c, eta_c, (h[0], h[2], h[3])) for g in range(N1)]
    jb = [chart(S3, nu[1], 2 * mp.pi * g / N2, Lc[1], cb[0], cb[1], (h[1], h[4], h[5]), rot) for g in range(N2)]
    obs = "--obs" in sys.argv
    if obs:
        nur = [nu[i] / mp.sqrt(1 + mu * nu[i]) for i in range(2)]
        GmL3, obs_chk = [], []
        for i, (jj, N, hL) in enumerate(((jc, N1, h[0]), (jb, N2, h[1]))):
            X3, ce, cl = reduced_action_grid(S3, jj, nu[i], nur[i], Lc[i], hL)
            GmL3.append(dft1(X3, N))
            obs_chk.append(dict(chart_action_err=float(ce), closed_form_err=float(cl)))
        print("G - Lam (charts at nu', 1-D DFT) %.1fs" % (time.time() - t0), obs_chk, flush=True)
    t1 = time.time()
    print("charts %.1fs" % (t1 - t0), flush=True)
    Q = [[embed([J[k] for J in jc], S6, CMAP, 0, N1, N2) for k in range(4)],
         [embed([J[k] for J in jb], S6, BMAP, 1, N1, N2) for k in range(4)]]
    qc, pc = Q[0][:2], Q[0][2:]
    qb, pb = Q[1][:2], Q[1][2:]
    # f = |p_c + p_b|^2 / 2 - nu_c nu_b / |q_c - q_b|
    Px, Py = pc[0] + pb[0], pc[1] + pb[1]
    dx, dy = qc[0] - qb[0], qc[1] - qb[1]
    kin = Px.mul(Px) + Py.mul(Py)
    r2 = dx.mul(dx) + dy.mul(dy)
    a0 = r2.c[0]
    inv0 = (ONE * ONE + 0) // a0                                   # 1/r2 at 2^FB
    isq = (ONE * ONE) // vec_isqrt(a0 * ONE)                       # r2^(-1/2) at 2^FB
    coefs = [isq]
    for k in range(1, DJ + 1):
        # binom(-1/2, k) r2^(-1/2 - k)
        cprev = coefs[-1]
        bk = mp.binomial(-0.5, k) / mp.binomial(-0.5, k - 1)
        z = fx(bk)
        coefs.append((((cprev * inv0) >> FB) * z) >> FB)
    g = r2.series(coefs)
    nucnb = fx(nu[0] * nu[1])
    f = FJ(S6, [(a >> 1) for a in kin.c], kin.deg) - g.smul(nucnb)
    P = f.smul(fx(mu))
    # broadcast every coefficient to the full grid
    Pg = np.array([np.broadcast_to(np.asarray(a, dtype=object), (N1, N2)).copy() if isinstance(a, np.ndarray)
                   else np.full((N1, N2), a, dtype=object) for a in P.c])
    t2 = time.time()
    print("P on the grid %.1fs" % (t2 - t1), flush=True)
    dft = DFT(N1, N2)
    kfull = [k if k < N1 // 2 else k - N1 for k in range(N1)]
    Pre, Pim = dft.forward(Pg, kfull)
    t3 = time.time()
    print("DFT(P) %.1fs" % (t3 - t2), flush=True)
    # the mode set S (k_b >= 0 half plane): |k_c| <= Kc, 0 <= k_b <= Kb, k != 0
    kcS = list(range(-Kc, Kc + 1))
    kbS = list(range(0, Kb + 1))
    colc = [kfull.index(k) for k in kcS]
    PSre = Pre[:, colc, :][:, :, : Kb + 1].copy()
    PSim = Pim[:, colc, :][:, :, : Kb + 1].copy()
    # the k_b = 0 column: keep k_c > 0 only (k_c < 0 by conjugation), drop k = 0
    zc = kcS.index(0)
    for t in range(PSre.shape[0]):
        PSre[t, : zc + 1, 0] = 0
        PSim[t, : zc + 1, 0] = 0
    inv = omega_inv_jets(S6, nu, Lc, Kc, Kb, kcS, kbS, DJ, hL=[h[0], h[1]])
    chi1re, chi1im = solve_hom(S6, PSre, PSim, inv, kcS, kbS, DJ)
    t4 = time.time()
    print("chi1 %.1fs" % (t4 - t3), flush=True)
    # A = P - 1/2 Pi_S P (grid values and angle derivatives), chi1 on the grid
    def inv_grid(Cre, Cim, deg):
        return dft.inverse(Cre, Cim, kcS, Kb, 2)

    def ramp(Cre, Cim, ks, axis):
        k = np.array(ks, dtype=object)
        kk = k.reshape(1, -1, 1) if axis == 0 else k.reshape(1, 1, -1)
        return -Cim * kk, Cre * kk

    # Pi_S P on the grid; the full-spectrum angle derivatives of A
    PSg = inv_grid(PSre, PSim, DJ)
    Ag = Pg - ((PSg + 1) >> 1)
    del Pg
    Are, Aim = Pre.copy(), Pim.copy()
    for t in range(Are.shape[0]):
        Are[t][np.ix_(colc, list(range(Kb + 1)))] -= (PSre[t] + 1) >> 1
        Aim[t][np.ix_(colc, list(range(Kb + 1)))] -= (PSim[t] + 1) >> 1
    # (the k_b = 0, k_c < 0 entries of Pi_S P were zeroed; the full-spectrum half plane keeps both signs of k_c at
    #  k_b = 0, so the conjugate entries are subtracted here as well)
    for t in range(Are.shape[0]):
        for a, kc in enumerate(kcS):
            if kc < 0:
                src = kcS.index(-kc)
                Are[t][colc[a], 0] -= (PSre[t][src, 0] + 1) >> 1
                Aim[t][colc[a], 0] += (PSim[t][src, 0] + 1) >> 1
    kb_all = list(range(dft.K2h))

    def inv_full(Cre, Cim):
        return dft.inverse(Cre, Cim, kfull, dft.K2h - 1, 1)

    del PSg
    Al = [inv_full(*ramp(Are, Aim, kfull, 0)), inv_full(*ramp(Are, Aim, kb_all, 1))]
    del Are, Aim
    chig = inv_grid(chi1re, chi1im, DJ)
    chil = [inv_grid(*ramp(chi1re, chi1im, kcS, 0), DJ), inv_grid(*ramp(chi1re, chi1im, kbS, 1), DJ)]
    t5 = time.time()
    print("inverse DFTs %.1fs" % (t5 - t4), flush=True)
    # G2 = {A, chi1}: sum_j A_lam_j chi_Lam_j - A_Lam_j chi_lam_j + A_xi_j chi_eta_j - A_eta_j chi_xi_j
    def fj(arr, deg):
        return FJ(S6, list(arr), deg)

    A, X = fj(Ag, DJ), fj(chig, DJ)
    AL = [fj(Al[0], DJ), fj(Al[1], DJ)]
    XL = [fj(chil[0], DJ), fj(chil[1], DJ)]
    hinv = [fx(1 / x) for x in h]
    G2 = None
    for j in range(2):
        t = AL[j].mul(X.du(j).smul(hinv[j]), DJ - 1) - A.du(j).smul(hinv[j]).mul(XL[j], DJ - 1)
        xv, ev = 2 + 2 * j, 3 + 2 * j
        t = t + A.du(xv).smul(hinv[xv]).mul(X.du(ev).smul(hinv[ev])) - A.du(ev).smul(hinv[ev]).mul(
            X.du(xv).smul(hinv[xv]))
        G2 = t if G2 is None else G2 + t
    del A, AL, Al, Ag                                       # (memory: the A side is not needed below)
    if obs:
        # F_i - Lam_i = D_i chi1 + D_i chi2 - 1/2 {D_i chi1, chi1} (`prod2.Prod2.run2`, the Lean approxIntegral2):
        # here the part D_i chi1 - 1/2 {D_i chi1, chi1} on the grid, degree DJ - 1 (as the float FmL)
        M3 = S6.M(DJ - 1)
        d2g = {}
        for a_, b_ in ((0, 0), (0, 1), (1, 1)):
            r1 = ramp(chi1re[:M3], chi1im[:M3], kcS if a_ == 0 else kbS, a_)
            d2g[(a_, b_)] = fj(inv_grid(*ramp(*r1, kcS if b_ == 0 else kbS, b_), DJ - 1), DJ - 1)
        FL = []
        for i in range(2):
            Di = XL[i]
            B1 = None
            for j in range(2):
                t = d2g[(min(i, j), max(i, j))].mul(X.du(j).smul(hinv[j]), DJ - 1) - \
                    Di.du(j).smul(hinv[j]).mul(XL[j], DJ - 1)
                xv, ev = 2 + 2 * j, 3 + 2 * j
                t = t + Di.du(xv).smul(hinv[xv]).mul(X.du(ev).smul(hinv[ev])) - Di.du(ev).smul(hinv[ev]).mul(
                    X.du(xv).smul(hinv[xv]))
                B1 = t if B1 is None else B1 + t
            FL.append(Di.trunc(DJ - 1) - B1.smul(1, 1))
            del B1
        del d2g
        print("{D_i chi1, chi1} %.1fs" % (time.time() - t5), flush=True)
    del X, XL, chil, chig
    Gg = np.array([np.broadcast_to(np.asarray(a, dtype=object), (N1, N2)).copy() if isinstance(a, np.ndarray)
                   else np.full((N1, N2), a, dtype=object) for a in G2.c])
    del G2
    t6 = time.time()
    print("G2 %.1fs" % (t6 - t5), flush=True)
    Gre, Gim = dft.forward(Gg, kfull)
    GSre = Gre[:, colc, :][:, :, : Kb + 1].copy()
    GSim = Gim[:, colc, :][:, :, : Kb + 1].copy()
    for t in range(GSre.shape[0]):
        GSre[t, : zc + 1, 0] = 0
        GSim[t, : zc + 1, 0] = 0
    chi2re, chi2im = solve_hom(S6, GSre, GSim, inv, kcS, kbS, DJ - 1)
    obs_res = None
    if obs:
        obs_res = observable_ranges(S6, S3, FL, GmL3, chi2re, chi2im, kcS, kbS, kfull, dft, inv_grid, ramp, fj,
                                    N1, N2, DJ, OUTB, nur, obs_chk)
        del FL
        print("F - G ranges %.1fs" % (time.time() - t6), flush=True)
    t7 = time.time()
    print("DFT(G2), chi2 %.1fs" % (t7 - t6), flush=True)

    # ---- T1, T2: l1 bounds of D_i (1 - Pi_S) P and D_i (1 - Pi_S) G2 on the cell (degree <= 3, |u| <= 1)
    def tail_l1(Cre, Cim, deg_max):
        res = []
        Mx = min(S6.M(3), Cre.shape[0])
        for i, kk in ((0, kfull), (1, kb_all)):
            tot = 0.0
            for t in range(Mx):
                for a, kc in enumerate(kfull):
                    for b in kb_all:
                        if abs(kc) <= Kc and b <= Kb:
                            continue
                        if b > dft.K2h - 1:
                            continue
                        w = (1 if b == 0 else 2) * abs(kc if i == 0 else b)
                        if w == 0:
                            continue
                        re, im = Cre[t][a, b], Cim[t][a, b]
                        if re or im:
                            tot += w * math.hypot(float(re), float(im)) / 2.0 ** FB
            res.append(tot)
        return res

    T1 = tail_l1(Pre, Pim, DJ)
    T2 = tail_l1(Gre, Gim, DJ - 1)
    t8 = time.time()
    print("tails %.1fs" % (t8 - t7), "T1", ["%.4e" % x for x in T1], "T2", ["%.4e" % x for x in T2], flush=True)

    # ---- output
    sh = FB - OUTB

    def pack(Cre, Cim, deg):
        outm = {}
        for t, mon in enumerate(S6.mons[: S6.M(deg)]):
            ent = {}
            for a, kc in enumerate(kcS):
                for b, kb in enumerate(kbS):
                    if kb == 0 and kc <= 0:
                        continue
                    re = (int(Cre[t][a, b]) + (1 << (sh - 1))) >> sh
                    im = (int(Cim[t][a, b]) + (1 << (sh - 1))) >> sh
                    if re or im:
                        ent["%d,%d" % (kc, kb)] = [re, im]
            outm[",".join(map(str, mon))] = ent
        return outm

    if cellq is None:
        cell = dict(Lam=[mp.nstr(x, 40) for x in Lc], xi=[mp.nstr(xi_c, 40), "0"], eta=["0", "0"], ec=str(ec),
                    h=[str(x) for x in H_CELL], vars=["dLam_c", "dLam_b", "dxi_c", "deta_c", "dxi_b", "deta_b"])
    else:
        cell = dict(plan=plan, index=int(opt("cell", "0")), slab=cellq["slab"], c=[str(x) for x in cellq["c"]],
                    h=[str(x) for x in cellq["h"]], a=str(cellq["a"]), b=str(cellq["b"]), rotated=rot is not None,
                    vars=["u_Lam_c", "u_Lam_b", "u_xi_c", "u_eta_c", "u_r", "u_t"],
                    map="x = c + M u: Lam_i = c_i + h_i u_i, xi_c = c_2 + h_2 u_2, eta_c = c_3 + h_3 u_3, "
                        "(xi_b, eta_b) = (c_4, c_5) + Rot(a, b) diag(h_4, h_5) (u_r, u_t)" if rot is not None else
                        "x = c + diag(h) u (box cell at the plan cell's centre, for the comparison)")
    res = dict(
        format="HD11964 order-2 generators, Taylor x Fourier, fixed point 2^-OUTB",
        cell=cell,
        model=dict(nu=[str(x) for x in m.nu], mu=str(m.mu), P="mu f, f = |p_c + p_b|^2/2 - nu_c nu_b/|q_c - q_b|",
                   bracket="{a,b} = sum_j a_lam b_Lam - a_Lam b_lam + a_xi b_eta - a_eta b_xi (Lean pb)"),
        S=dict(Kc=Kc, Kb=Kb, note="0 < |k|, |k_c| <= Kc, |k_b| <= Kb; stored k_b > 0 or (k_b = 0, k_c > 0)"),
        convention="chi(lam, u) = sum_m u^m sum_k c[m][k] e^{i (k_c lam_c + k_b lam_b)}, c[-k] = conj c[k]",
        OUTB=OUTB, FB=FB, grid=[N1, N2], DJ=DJ,
        chi1=pack(chi1re, chi1im, DJ), chi2=pack(chi2re, chi2im, DJ - 1),
        T1_l1=T1, T2_l1=T2, obs=obs_res,
        seconds=dict(charts=t1 - t0, P=t2 - t1, dftP=t3 - t2, chi1=t4 - t3, inv=t5 - t4, G2=t6 - t5, chi2=t7 - t6,
                     tails=t8 - t7))
    del Pre, Pim, Gre, Gim, Gg, chi1re, chi1im, chi2re, chi2im
    if "--check" in sys.argv:
        check(res, N1, N2, Kc, Kb, [float(x) for x in Lc], [float(xi_c), float(cb[0])], [float(eta_c), float(cb[1])],
              [float(x) for x in hq], None if rot is None else math.atan2(float(rot[1]), float(rot[0])), DJ)
    with gzip.open(out_path, "wt") as fh:
        json.dump(res, fh)
    print("wrote", out_path, flush=True)


def load_box(path, name, P=128):
    """For kamx-hd-layer: read a generator ("chi1" or "chi2") and expand it to the full box at scale 2^P, keyed as
    `tf_slice.py`'s two-angle nodes: {monomial tuple: {(k_c, k_b): (re, im)}} with c[-k] = conj c[k]."""
    with gzip.open(path, "rt") as fh:
        res = json.load(fh)
    sh = res["OUTB"] - P
    out = {}
    for mk, ent in res[name].items():
        mon = tuple(int(x) for x in mk.split(","))
        box = {}
        for kk, (re, im) in ent.items():
            kc, kb = map(int, kk.split(","))
            r = (re + (1 << (sh - 1))) >> sh if sh > 0 else re << (-sh)
            i = (im + (1 << (sh - 1))) >> sh if sh > 0 else im << (-sh)
            if r or i:
                box[(kc, kb)] = (r, i)
                box[(-kc, -kb)] = (r, -i)
        out[mon] = box
    return out


def check(res, N1, N2, Kc, Kb, Lc, xi, eta, hh, phi, DJ):
    """float64 cross-check: prod2.py's construction (unnormalised jets, physical displacements) on the same grid,
    rotated into the cell frame when phi is given (`cover2_fit.rotate`); compare the S-box coefficients of chi1,
    chi2 after normalisation by h^m."""
    from prod2 import Prod2
    nu = [float(HM.R(x)) for x in HM.Model().nu]
    mu = float(HM.R(HM.Model().mu))
    pr = Prod2(nu, mu, N1=N1, N2=N2, N=DJ - 1, K1solve=Kc, K2solve=Kb)
    pr.setup(Lc, xi, eta)
    P = pr.f.scale(mu)
    chi1, Rs1 = pr.solve(P)
    G2 = pr.bracket(P - Rs1.scale(0.5), chi1)
    chi2, _ = pr.solve(G2)
    if phi is not None:
        from cover2_fit import rotate
        chi1, chi2 = rotate(chi1, phi), rotate(chi2, phi)
    out = {}
    for name, J, deg in (("chi1", chi1, DJ), ("chi2", chi2, DJ - 1)):
        C = np.fft.rfft2(J.c, axes=(1, 2)) / (N1 * N2)
        worst, scale = 0.0, 0.0
        for t, mon in enumerate(pr.S6.mons[: pr.S6.M(deg)]):
            key = ",".join(map(str, mon))
            hm = np.prod([hh[j] ** e for j, e in enumerate(mon)])
            for kk, (re, im) in res[name].get(key, {}).items():
                kc, kb = map(int, kk.split(","))
                v = complex(re, im) / 2.0 ** res["OUTB"]
                w = C[t][kc % N1, kb] * hm
                worst = max(worst, abs(v - w))
                scale = max(scale, abs(v))
        out[name] = dict(max_abs_diff=worst, max_abs_coef=scale)
    print("float64 cross-check", out, flush=True)
    res["float64_check"] = out


# ------------------------------------------------------------------------- the fitted cover's cells
def plan_cells(path):
    """The distinct cells of a rational cover plan (`cover2_plan_lean.py`'s JSON, the data of
    `HD11964.CoverPlan.fitPlan`), in plan order: dicts with the slab index and exact c, h (Fractions), a, b."""
    with open(path) as fh:
        plan = json.load(fh)
    out, seen = [], set()
    for si, s in enumerate(plan["slabs"]):
        cands = []
        if s["disc"] is not None:
            cands.append((s["disc"]["c"], s["disc"]["h"], s["disc"]["a"], s["disc"]["b"]))
        for w in s["wedges"]:
            cands.append((w["c"], w["h"], w["frame"][0], w["frame"][1]))
        for c, h, a, b in cands:
            key = (tuple(c), tuple(h), a, b)
            if key in seen:
                continue
            seen.add(key)
            out.append(dict(slab=si, c=[HM.Fr(x) for x in c], h=[HM.Fr(x) for x in h], a=HM.Fr(a), b=HM.Fr(b)))
    return out


def plan_grid(cq, m):
    """The grid of `cover2_fit.run_cell` for the cell: `gate.grid_for` at the cell's largest e_c and e_b,
    N1 >= 256, N2 >= 64."""
    import gate
    from cover2 import ecc_of_xi
    c, h = [float(x) for x in cq["c"]], [float(x) for x in cq["h"]]
    Lmin = [c[0] - h[0], c[1] - h[1]]
    rc = float(cq["a"]) * c[4] + float(cq["b"]) * c[5]
    corner = math.hypot(abs(rc) + h[4], h[5])
    emax = [ecc_of_xi(min(c[2] + h[2], 0.2), Lmin[0]), ecc_of_xi(min(corner, 0.2), Lmin[1])]
    nu = [float(HM.R(x)) for x in m.nu]
    a = [(c[i] / nu[i]) ** 2 for i in range(2)]
    N1, N2 = gate.grid_for(emax[0], emax[1], a)
    return max(N1, 256), max(N2, 64)


def compare(rot_path, box_path, out_json):
    """The rotated expansion against the box expansion at the same centre, coefficient by coefficient and mode by
    mode, in exact integer arithmetic: the box polynomial in u' (x_b = c_b + diag(h') u') is pushed through the exact
    substitution u' = diag(1/h') Rot(a, b) diag(h) u and compared with the rotated polynomial in u; the differences
    are reported in units of 2^-OUTB (both files at the same OUTB)."""
    from fractions import Fraction
    R = [json.load(gzip.open(p, "rt")) for p in (rot_path, box_path)]
    cr, cbx = R[0]["cell"], R[1]["cell"]
    assert cr["c"] == cbx["c"] and R[0]["grid"] == R[1]["grid"] and R[0]["S"] == R[1]["S"] and R[0]["OUTB"] == R[1]["OUTB"]
    assert cr["rotated"] and not cbx["rotated"]
    a, b = Fraction(cr["a"]), Fraction(cr["b"])
    h = [Fraction(x) for x in cr["h"]]
    hp = [Fraction(x) for x in cbx["h"]]
    assert h[:4] == hp[:4]
    # u'_4 = al1 u_4 + al2 u_5, u'_5 = be1 u_4 + be2 u_5
    al1, al2 = a * h[4] / hp[4], -b * h[5] / hp[4]
    be1, be2 = b * h[4] / hp[5], a * h[5] / hp[5]
    out = dict(rot=rot_path, box=box_path, cell=dict(c=cr["c"], h=cr["h"], a=cr["a"], b=cr["b"]),
               OUTB=R[0]["OUTB"], grid=R[0]["grid"], S=R[0]["S"])
    for name in ("chi1", "chi2"):
        rotc, boxc = R[0][name], R[1][name]
        # target monomial -> list of (Fraction coefficient, source monomial key)
        terms = {}
        for mk in boxc:
            mon = tuple(int(x) for x in mk.split(","))
            poly = {(0, 0): Fraction(1)}
            for f in [(al1, al2)] * mon[4] + [(be1, be2)] * mon[5]:
                new = {}
                for (p, q), v in poly.items():
                    new[(p + 1, q)] = new.get((p + 1, q), 0) + v * f[0]
                    new[(p, q + 1)] = new.get((p, q + 1), 0) + v * f[1]
                poly = new
            for (p, q), v in poly.items():
                if v:
                    t = ",".join(map(str, mon[:4] + (p, q)))
                    terms.setdefault(t, []).append((v, mk))
        worst, worst_at, scale, nmodes = 0.0, None, 0, 0
        per_deg = {}
        for t in set(terms) | set(rotc):
            D = 1
            for v, _ in terms.get(t, []):
                D = D * v.denominator // math.gcd(D, v.denominator)
            modes = set(rotc.get(t, {}))
            for _, mk in terms.get(t, []):
                modes |= set(boxc[mk])
            deg = sum(int(x) for x in t.split(","))
            for kk in modes:
                acc_re, acc_im = 0, 0
                for v, mk in terms.get(t, []):
                    ent = boxc[mk].get(kk)
                    if ent:
                        z = v.numerator * (D // v.denominator)
                        acc_re += z * ent[0]
                        acc_im += z * ent[1]
                r = rotc.get(t, {}).get(kk, [0, 0])
                d = max(abs(acc_re - r[0] * D), abs(acc_im - r[1] * D)) / D
                scale = max(scale, abs(r[0]), abs(r[1]))
                per_deg[deg] = max(per_deg.get(deg, 0.0), float(d))
                nmodes += 1
                if d > worst:
                    worst, worst_at = float(d), (t, kk)
        out[name] = dict(max_abs_diff_units=worst, at=worst_at, max_abs_coef_units=scale,
                         max_abs_diff_units_per_degree={str(k): v for k, v in sorted(per_deg.items())},
                         entries=nmodes, relative=worst / scale if scale else 0.0)
        print(name, out[name], flush=True)
    if out_json:
        with open(out_json, "w") as fh:
            json.dump(out, fh, indent=1)


if __name__ == "__main__":
    main()
