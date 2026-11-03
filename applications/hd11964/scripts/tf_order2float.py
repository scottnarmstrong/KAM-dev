#!/usr/bin/env python3
"""HD11964 phase 2 (HD-SLAB45): the float64 version of the majorant mirror `tf_order2m.py` (untrusted tooling; an
estimate, no kernel). The same program, the same blocks and majorant rules (design A, with `--fwd-slow` the emulated
forward-mode slow derivatives), but the polynomial parts are float64 Fourier coefficient arrays on the box instead
of bit-exact packed nodes: products are FFT convolutions (about 1 s each), so a cell takes minutes instead of hours.
It carries no rounding: the packed nodes' radii (fixed point at 2^-64, per coefficient) are absent.

What it measures, against `tf_order2m.py` (HD-SLAB45 in `docs/campaign/handoffs/HD-LAYER-A.md`):
- With the same rules and matched inputs it agrees term by term within 1.0-1.3x (a small box).
- At full size `tf_order2m.py` is 1.3-4.4x higher. This is mainly the packed rounding: absolute, multiplied by the
  bracket constants, and carried as scalars through the tails, ramps and slow derivatives. `tf_order2m.py` also
  over-counts the node radii.
- So this tool is design A with negligible rounding.

Diagnostics (the defaults are unchanged by them):
- `--scalar-reduce`: a product's out-of-box part (the window -> box reduce) as a scalar radius (its weighted l1,
  weights 1.007^|k|), as on the packed nodes. The default keeps it per mode in the window majorant. No measurable
  difference.
- `--weighted-rem`: the final majorant summed with the weights 1.007^|k|. The default sums it unweighted (the bound
  on real angles).
- `--f-mass=X`: the pair function's scalar mass set to X (the packed radii that `tf_order2m.py` reports for f).
- `--round=P`: emulated packed rounding (crude). Every product, slow derivative, rescale and scaling adds 2^-P per
  nonzero real or imaginary coefficient (weighted 1.007^|k|) to the scalar `mass`.
- `--fold`: the bracket constants folded into the derivative factors (`u_j` scaled by `1/(f h_j)` before the
  products; HD-RUNG2 D5). With `--round` it measures whether folding makes the rounding negligible.

Models: `A` (M, 2K0+1, 2K1+1) complex (the coefficient of u^m, mode (k_c, k_b) at [m, k_c+K0, k_b+K1]), a majorant
`maj` on the window (4K0+1, 4K1+1), `mass` and `tail` scalars (as `tf_order2m.py`). The bound adds the weighted l1
of the coefficients at s^|m| (weights 1.007^|k|, as the packed norm) and the majorant.
Usage: python3 -I tf_order2float.py CELL.json GEN.json.gz OUT.json [--s=7/8] [--Kc=80] [--Kb=20] [--fwd-slow]
       [--planets=0,1] [--scalar-reduce] [--weighted-rem] [--f-mass=X] [--round=P].
Run under the 8 GB cap with OMP_NUM_THREADS=1. Apache-2.0.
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
import tf_order2m as O2M  # noqa: E402

TS = O2M.TS
M, MONS, IDX, DEG, D = TS.M, TS.MONS, TS.IDX, TS.DEG, TS.D
opt = TS.opt
FWD_SLOW = "--fwd-slow" in sys.argv
SCALAR_REDUCE = "--scalar-reduce" in sys.argv      # the out-of-box part as a scalar radius (as tf_order2m.py)
WEIGHTED_REM = "--weighted-rem" in sys.argv        # the final majorant summed with the weights 1.007^|k|
RND = 2.0 ** -int(opt("round", "0")) if opt("round", None) else 0.0   # emulated packed rounding (2^-P absolute)
FOLD = "--fold" in sys.argv                         # the chart scales 1/(f h_j) on the derivative factors (HD-RUNG2 D5)


class CL(list):
    """The bracket constants of a level, with the per-coordinate factors `fj` (for `--fold`)."""
    fj = None
NV = 6


class FTF:
    __slots__ = ("name", "A", "maj", "mass", "tail", "strip", "level", "_abs")

    def __init__(self, name, A, maj, mass=0.0, tail=0.0, strip=0, level=0):
        self.name, self.A, self.maj, self.mass, self.tail = name, A, maj, float(mass), float(tail)
        self.strip, self.level, self._abs = strip, level, None


class Geo:
    """Box and window grids; the window majorant grid is `tf_order2m.Grid`'s (`shape`, `K0`, `K1`, `absk`)."""

    def __init__(self, K0, K1):
        self.K0, self.K1 = K0, K1
        self.box = (2 * K0 + 1, 2 * K1 + 1)
        self.shape = (4 * K0 + 1, 4 * K1 + 1)
        kc = np.arange(-2 * K0, 2 * K0 + 1)
        kb = np.arange(-2 * K1, 2 * K1 + 1)
        self.absk = (np.abs(kc)[:, None] * np.ones(len(kb))[None, :], np.ones(len(kc))[:, None] * np.abs(kb)[None, :])
        bc = np.arange(-K0, K0 + 1)
        bb = np.arange(-K1, K1 + 1)
        self.bk = (bc[:, None] * np.ones(len(bb))[None, :], np.ones(len(bc))[:, None] * bb[None, :])
        self.w = 1.007 ** (np.abs(self.bk[0]) + np.abs(self.bk[1]))
        self.wwin = 1.007 ** (self.absk[0] + self.absk[1])
        f0 = 1 << (4 * K0).bit_length()
        f1 = 1 << (4 * K1).bit_length()
        self.pad = (f0, f1)

    def to_window(self, b):
        """A box array (nonnegative) placed on the window grid."""
        out = np.zeros(self.shape)
        out[self.K0:3 * self.K0 + 1, self.K1:3 * self.K1 + 1] = b
        return out


class RunF:
    def __init__(self, G, s, rhos):
        self.G, self.s, self.rhos = G, F(s), rhos
        self.count = {}

    def _n(self, k, v=1):
        self.count[k] = self.count.get(k, 0) + v

    def tag(self, T, strip, level):
        T.strip, T.level = strip, level
        return T

    def zero(self):
        return np.zeros(self.G.shape)

    def setm(self, T, maj, mass=0.0, tail=0.0):
        T.maj, T.mass, T.tail = maj, float(mass), float(tail)
        return T

    # -- absolute arrays by degree (on the window grid)
    def Adeg(self, T):
        if T._abs is None:
            arr = []
            for d in range(D + 1):
                idx = [k for k in range(M) if DEG[k] == d]
                arr.append(self.G.to_window(np.abs(T.A[idx]).sum(axis=0)))
            T._abs = arr
        return T._abs

    def absall(self, T):
        return sum(self.Adeg(T))

    def l1(self, T):
        return float(self.absall(T).sum() + T.maj.sum() + T.mass + T.tail)

    def rnd(self, T):
        """The emulated packed rounding radius of a fresh model: 2^-P per nonzero real or imaginary coefficient."""
        if not RND:
            return 0.0
        nz = (T.A.real != 0).astype(float) + (T.A.imag != 0).astype(float)
        return RND * float((nz * self.G.w[None, :, :]).sum())

    # -- blocks
    def pin(self, A_, name):
        return A_

    def mul2(self, A_, B_, name):
        G = self.G
        pad = G.pad
        FA = [np.fft.fft2(A_.A[i], pad) if np.any(A_.A[i]) else None for i in range(M)]
        FB = [np.fft.fft2(B_.A[j], pad) if np.any(B_.A[j]) else None for j in range(M)]
        out = np.zeros_like(A_.A)
        outside = self.zero()
        for k in range(M):
            acc = None
            for i in range(M):
                if FA[i] is None:
                    continue
                mk = MONS[k]
                rest = tuple(a - b for a, b in zip(mk, MONS[i]))
                if min(rest) < 0:
                    continue
                j = IDX[rest]
                if FB[j] is None:
                    continue
                t = FA[i] * FB[j]
                acc = t if acc is None else acc + t
            if acc is None:
                continue
            full = np.fft.ifft2(acc)[:4 * G.K0 + 1, :4 * G.K1 + 1]   # linear convolution, mode 0 at (2K0, 2K1)
            out[k] = full[G.K0:3 * G.K0 + 1, G.K1:3 * G.K1 + 1]
            w = np.abs(full)
            w[G.K0:3 * G.K0 + 1, G.K1:3 * G.K1 + 1] = 0.0
            outside += w                                        # the out-of-box part of the window: majorant
        T = FTF(name, out, self.zero())
        # the majorant: inputs' remainders, the truncation by degree classes, the out-of-box part
        aA, aB = self.absall(A_), self.absall(B_)
        if SCALAR_REDUCE:
            red, maj = float((outside * G.wwin).sum()), self.zero()
        else:
            red, maj = 0.0, outside
        ov = 0.0
        for x, y in ((aA, B_.maj), (A_.maj, aB), (A_.maj, B_.maj)):
            if x.any() and y.any():
                c, o = O2M.conv(x, y, G.shape)
                maj = maj + c
                ov += o
        dA, dB = self.Adeg(A_), self.Adeg(B_)
        for d1 in range(D + 1):
            for d2 in range(D + 1):
                if d1 + d2 > D and dA[d1].any() and dB[d2].any():
                    c, o = O2M.conv(dA[d1], dB[d2], G.shape)
                    maj = maj + c
                    ov += o
        nA, nB = self.l1(A_), self.l1(B_)
        self._n("mul")
        red += self.rnd(T)
        return self.tag(self.setm(T, maj, A_.mass * nB + nA * B_.mass + red, A_.tail * nB + nA * B_.tail + ov),
                        max(A_.strip, B_.strip), A_.level)

    def add2(self, A_, B_, name):
        T = FTF(name, A_.A + B_.A, A_.maj + B_.maj, A_.mass + B_.mass, A_.tail + B_.tail)
        return self.tag(T, max(A_.strip, B_.strip), A_.level)

    def neg(self, A_, name):
        return self.tag(FTF(name, -A_.A, A_.maj.copy(), A_.mass, A_.tail), A_.strip, A_.level)

    def scaleq(self, A_, c, name):
        cf = float(c)
        T = FTF(name, A_.A * cf, A_.maj * abs(cf), A_.mass * abs(cf), A_.tail * abs(cf))
        T.mass += self.rnd(T)
        return self.tag(T, A_.strip, A_.level)

    def ramp(self, A_, axis, name):
        G = self.G
        km = 2 * (G.K0 if axis == 0 else G.K1)
        out = A_.A * (1j * G.bk[axis])[None, :, :]
        self._n("ramp")
        return self.tag(FTF(name, out, A_.maj * G.absk[axis], A_.mass * km, A_.tail * 2 * km), A_.strip + 1, A_.level)

    def dU(self, A_, j, s, name):
        out = np.zeros_like(A_.A)
        sf = float(s)
        for k in range(M):
            m = list(MONS[k])
            m[j] += 1
            src = IDX.get(tuple(m))
            if src is None:
                continue
            out[k] = A_.A[src] * ((MONS[k][j] + 1) * sf ** DEG[k])
        T = FTF(name, out, None)
        f = 1.0 / (1.0 - sf)
        if FWD_SLOW:
            absA, absD = self.absall(A_), self.absall(T)
            with np.errstate(divide="ignore", invalid="ignore"):
                rel = np.where(absA > 0, A_.maj / np.where(absA > 0, absA, 1.0), 0.0)
            mj = np.where(absA > 0, (D + 2) * rel * absD, A_.maj * f)
        else:
            mj = A_.maj * f
        self._n("dU")
        return self.tag(self.setm(T, mj, A_.mass * f + self.rnd(T), A_.tail * f), A_.strip, A_.level + 1)

    def rescale(self, A_, s, name):
        sf = float(s)
        fac = np.array([sf ** DEG[k] for k in range(M)])[:, None, None]
        T = FTF(name, A_.A * fac, A_.maj.copy(), A_.mass, A_.tail)
        T.mass += self.rnd(T)
        return self.tag(T, A_.strip, A_.level + 1)

    def tail(self, A_, Kc, Kb, name):
        G = self.G
        out = A_.A.copy()
        out[:, G.K0 - Kc:G.K0 + Kc + 1, G.K1 - Kb:G.K1 + Kb + 1] = 0.0
        m = A_.maj.copy()
        m[2 * G.K0 - Kc:2 * G.K0 + Kc + 1, 2 * G.K1 - Kb:2 * G.K1 + Kb + 1] = 0.0
        return self.tag(FTF(name, out, m, A_.mass, A_.tail), A_.strip, A_.level)

    def bracket(self, a, b, cs, name):
        pairs = (("lc", "u0", cs[0]), ("lb", "u1", cs[1]), ("u2", "u3", cs[2]), ("u4", "u5", cs[3]))
        fj = getattr(cs, "fj", None)
        if FOLD and fj is not None:
            # the chart scales folded into the derivative factors before the products (HD-RUNG2 D5)
            a = {k_: (self.scaleq(v_, fj[int(k_[1])], "") if k_[0] == "u" else v_) for k_, v_ in a.items()}
            b = {k_: (self.scaleq(v_, fj[int(k_[1])], "") if k_[0] == "u" else v_) for k_, v_ in b.items()}
            pairs = tuple((p_, q_, 1) for p_, q_, _ in pairs)
        acc = None
        for p, q, c in pairs:
            t1 = self.mul2(a[p], b[q], "")
            t2 = self.mul2(a[q], b[p], "")
            d = self.add2(t1, self.neg(t2, ""), "")
            if c != 1:
                d = self.scaleq(d, c, "")
            acc = d if acc is None else self.add2(acc, d, "")
        acc.name = name
        return acc

    def ders(self, A, s, name):
        out = {}
        for ax, key in ((0, "lc"), (1, "lb")):
            out[key] = self.rescale(self.ramp(A, ax, ""), s, "")
        for j in range(NV):
            out["u%d" % j] = self.dU(A, j, s, "")
        return out

    def bound(self, A_, s):
        sf = float(s)
        fac = np.array([sf ** DEG[k] for k in range(M)])[:, None, None]
        poly = float((np.abs(A_.A) * fac * self.G.w[None, :, :]).sum())
        mj = float((A_.maj * self.G.wwin).sum()) if WEIGHTED_REM else float(A_.maj.sum())
        return poly + mj + A_.mass + A_.tail, poly


# -------------------------------------------------------------------------------------------------- inputs
def leaves(G, cell):
    """dx, dy, Px, Py as float box arrays from the chart data (as `tf_slice.leaves`)."""
    FB = cell["FB"]
    spec = dict(dx=(("c", "qx", 1), ("b", "qx", -1)), dy=(("c", "qy", 1), ("b", "qy", -1)),
                Px=(("c", "px", 1), ("b", "px", 1)), Py=(("c", "py", 1), ("b", "py", 1)))
    out = {}
    for name, parts in spec.items():
        A = np.zeros((M,) + G.box, complex)
        for k6, m6 in enumerate(MONS):
            for pl, fn, sg in parts:
                vmap = TS.CMAP if pl == "c" else TS.BMAP
                if any(m6[j] for j in range(NV) if j not in vmap):
                    continue
                mon3 = ",".join(str(m6[j]) for j in vmap)
                data = cell[pl]["funcs"][fn][mon3]
                for k, (re, im) in enumerate(data):
                    v = complex(re, im) / 2.0 ** FB * sg
                    for kk, vv in ((k, v), (-k, v.conjugate())) if k else ((0, v),):
                        if pl == "c" and abs(kk) <= G.K0:
                            A[k6, kk + G.K0, G.K1] += vv
                        if pl == "b" and abs(kk) <= G.K1:
                            A[k6, G.K0, kk + G.K1] += vv
        out[name] = A
    return out


def grid_eval(G, A, N0, N1):
    """The coefficient functions on an N0 x N1 angle grid (real parts): array (M, N0, N1)."""
    out = np.zeros((M, N0, N1))
    for k in range(M):
        Z = np.zeros((N0, N1), complex)
        Z[np.ix_(np.arange(-G.K0, G.K0 + 1) % N0, np.arange(-G.K1, G.K1 + 1) % N1)] = A[k]
        out[k] = np.real(np.fft.ifft2(Z) * N0 * N1)
    return out


def to_box(G, Gr):
    N0, N1 = Gr.shape[1], Gr.shape[2]
    out = np.zeros((M,) + G.box, complex)
    for k in range(M):
        Z = np.fft.fft2(Gr[k]) / (N0 * N1)
        out[k] = Z[np.ix_(np.arange(-G.K0, G.K0 + 1) % N0, np.arange(-G.K1, G.K1 + 1) % N1)]
    return out


def pair_function(R, G, cell, lm, newton=3):
    """f = |P|^2/2 - nu/|dq| as a float model with its majorant (as `tf_order2m.slice_majorant`)."""
    Lv = leaves(G, cell)
    L = {n: FTF(n, A, lm[n]) for n, A in Lv.items()}
    sq = {n: R.mul2(L[n], L[n], n + "2") for n in L}
    r2 = R.add2(sq["dx"], sq["dy"], "r2")
    kin = R.add2(sq["Px"], sq["Py"], "kin")
    # candidates S ~ sqrt(r2), Y ~ 1/S: float jets on a grid, then Newton steps in the model arithmetic
    N0, N1 = 4 * G.K0 + 4, 4 * G.K1 + 4
    Gr = grid_eval(G, r2.A, N0, N1)
    a0 = Gr[0]
    co = [np.sqrt(a0)]
    b = 1.0
    for k in range(1, D + 1):
        b = b * (0.5 - (k - 1)) / k
        co.append(b * a0 ** (0.5 - k))
    Sg = TS.jet_series(Gr, co)
    Yg = TS.jet_series(Sg, [(-1) ** k / Sg[0] ** (k + 1) for k in range(D + 1)])
    zero = R.zero()
    S = FTF("S", to_box(G, Sg), zero.copy())
    Y = FTF("Y", to_box(G, Yg), zero.copy())
    for _ in range(newton):
        SY = R.mul2(S, Y, "")
        E = R.add2(R.scaleq(SY, -1, ""), FTF("", np.zeros_like(SY.A), R.zero()), "")
        E.A[0, G.K0, G.K1] += 1.0                           # 1 - S Y
        Yn = R.add2(Y, R.mul2(Y, E, ""), "")
        S2 = R.mul2(S, S, "")
        D2 = R.add2(r2, R.scaleq(S2, -1, ""), "")
        Sn = R.add2(S, R.scaleq(R.mul2(Y, D2, ""), 0.5, ""), "")
        S = FTF("S", Sn.A, R.zero())
        Y = FTF("Y", Yn.A, R.zero())
    SS = R.mul2(S, S, "SS")
    E2 = R.add2(SS, R.scaleq(r2, -1, ""), "E2")             # S^2 - r2 (majorant: SS and r2's)
    absE2 = R.absall(E2) + E2.maj
    c, o = O2M.conv(absE2, R.absall(Y), G.shape)
    s_tf = FTF("s", S.A, 0.55 * c, 0.55 * (E2.mass + E2.tail) * R.l1(Y), 0.55 * o)
    SYp = R.mul2(s_tf, Y, "SYp")
    E1 = R.scaleq(SYp, -1, "E1")
    E1.A[0, G.K0, G.K1] += 1.0
    nE1 = R.l1(E1)
    assert nE1 < 0.9, "inv residual %.3g" % nE1
    absE1 = R.absall(E1) + E1.maj
    c, o = O2M.conv(R.absall(Y), absE1, G.shape)
    y_tf = FTF("y", Y.A, c / (1 - nE1), (E1.mass + E1.tail) * R.l1(Y) / (1 - nE1), o / (1 - nE1))
    nu = float(F(cell["nu"][0]))
    f = R.add2(R.scaleq(kin, 0.5, ""), R.scaleq(y_tf, -nu, ""), "f")
    return f, dict(r2_l1=float(R.absall(r2).sum()), E1_l1=nE1, E2_l1=float(R.absall(E2).sum() + E2.maj.sum()))


def generator(G, path, name, R0):
    """A generator (degree <= 3) in v0 = u / R0 as a float box array."""
    with gzip.open(path, "rt") as fh:
        res = json.load(fh)
    OUTB = res["OUTB"]
    A = np.zeros((M,) + G.box, complex)
    for mk, ent in res[name].items():
        mon = tuple(int(x) for x in mk.split(","))
        if sum(mon) > D:
            continue
        k6 = IDX[mon]
        fac = float(F(R0) ** sum(mon)) / 2.0 ** OUTB
        for kk, (re, im) in ent.items():
            kc, kb = map(int, kk.split(","))
            v = complex(re, im) * fac
            for (p, q, vv) in ((kc, kb, v), (-kc, -kb, v.conjugate())):
                if abs(p) <= G.K0 and abs(q) <= G.K1:
                    A[k6, p + G.K0, q + G.K1] = vv
    return A, res


def main():
    cell = json.load(open(sys.argv[1]))
    gen_path, out_path = sys.argv[2], sys.argv[3]
    s = F(opt("s", "7/8"))
    R0 = 1 / s ** 2
    assert F(cell.get("R0", "1")) == R0
    Kc, Kb = int(opt("Kc", "80")), int(opt("Kb", "20"))
    planets = [int(x) for x in opt("planets", "0,1").split(",")]
    rho = F(opt("rho", "1/1000"))
    rhos = [rho * (4 - k) / 4 for k in range(4)] + [F(0)]
    K0, K1 = cell["c"]["K"], cell["b"]["K"]
    t0 = time.time()
    G = Geo(K0, K1)
    R = RunF(G, s, rhos)
    lm = O2M.leaf_majorants(G, cell, None)
    f, info = pair_function(R, G, cell, lm)
    if opt("f-mass", None) is not None:              # diagnostic: the pair function's scalar mass set to X (the
        f.mass = float(F(opt("f-mass", "0")))        # packed rounding radii that tf_order2m.py reports for f)
    t1 = time.time()
    print("pair function %.0fs: l1 %.3g, majorant %.3g, mass %.3g; %s" % (t1 - t0, R.absall(f).sum(), f.maj.sum(),
                                                                        f.mass, info),
          flush=True)
    mu = float(F(cell["mu"]))
    Pm = R.tag(R.scaleq(f, mu, "Pmu"), 0, 0)
    A1, res = generator(G, gen_path, "chi1", R0)
    A2, _ = generator(G, gen_path, "chi2", R0)
    t1m, t2m, gfl = O2M.gen_majorants(G, gen_path, R0, Kc, Kb)
    hgen = [F(x) for x in res["cell"]["h"]]
    hc = [F(x) for x in cell["hq"]]
    assert hgen == hc, "generator and chart cells differ: %s %s" % (hgen, hc)
    X1 = R.tag(FTF("X1", A1, t1m), 0, 0)
    X2 = R.tag(FTF("X2", A2, np.zeros(G.shape)), 0, 0)
    pc = cell["plan_cell"]["c"]
    nu = [F(x) for x in cell["nu"]]
    Lam = [F(pc[0]), F(pc[1])]
    omega = [float(nu[0] ** 3 / Lam[0] ** 3), float(nu[1] ** 3 / Lam[1] ** 3)]

    def consts(level):
        f_ = R0 * s ** (level - 1)
        out = CL([1 / (f_ * hc[0]), 1 / (f_ * hc[1]), 1 / (f_ * f_ * hc[2] * hc[3]), 1 / (f_ * f_ * hc[4] * hc[5])])
        out.fj = [1 / (f_ * hc[j]) for j in range(6)]
        return out

    terms = O2M.program(R, Pm, X1, X2, t2m, consts, s, Kc, Kb, planets, omega)
    t2 = time.time()
    summ = dict(cell=cell.get("plan_cell"), K=[K0, K1], s=str(s), fwd_slow=FWD_SLOW, omega=omega, info=info,
                scalar_reduce=SCALAR_REDUCE, weighted_rem=WEIGHTED_REM, f_mass=f.mass, round=opt("round", None),
                fold=FOLD,
                f_l1=float(R.absall(f).sum()), f_maj=float(f.maj.sum()), P_maj=float(Pm.maj.sum()),
                chi1_flagged=gfl, terms=terms, pair_s=t1 - t0, program_s=t2 - t1, counts=R.count)
    json.dump(summ, open(out_path, "w"), indent=1)
    print("done %.0fs" % (t2 - t0), flush=True)


if __name__ == "__main__":
    main()
