#!/usr/bin/env python3
"""HD11964 phase 2 (HD-LAYER-PIECES): the order-2 identity terms of one fitted cell as Taylor x Fourier kernel blocks
(untrusted tooling: the bit-exact mirror `scripts/packed_tf/tfmirror.py` computes every block the kernel re-checks).

The identity (`chartRate_approxIntegral₂`, planet i, D_i = d/d lambda_i):
    {F_i, H} = -T1 - T2 + T3 + T4 - T5/2,   T1 = D_i r1, T2 = D_i r2, T3 = {D_i r1, chi1}, T4 = {D_i chi2, P},
    T5 = {{D_i chi1, chi1}, P},   r1 = (1 - Pi_S) P,  r2 = (1 - Pi_S) G2,  G2 = {P - Pi_S P / 2, chi1},
    F_i - Lam_i = D_i chi1 + D_i chi2 - {D_i chi1, chi1} / 2.
The models live in the base variable v0 of the enlarged cell (u = R0 v0, R0 = 1/s^2, the fitted cell is |u| <= 1) on the
strip rho0 = W.rho; a slow-variable derivative goes one level down (v_l = s v_{l+1}, `TFPin.dU_of_remZ`, the dyadic
factors (m_j + 1) s^|m| exact), an angle derivative one strip down (`tfDThOk`, the closed-form ramp). Every model that
is differentiated is pinned first (`TFModelS.pin`). The brackets in the chart variables:
    {A, B} = sum_j (A_lam_j B_Lam_j - A_Lam_j B_lam_j) + (A_xi_c B_eta_c - A_eta_c B_xi_c) + (A_u_r B_u_t - A_u_t B_u_r) / ...
with d/dLam_j = (R0 h_j s^l)^-1 d/dv_l (the rotation of (xi_b, eta_b) has determinant 1: the pair keeps its form,
scaled by 1/(h_4 h_5)). The constants c are rounded to z/2^P (`tfScaleZOk`); |c - z/2^P| sup|...| goes into the
remainder (`TFModelS.perturb`).

REMAINDERS ARE PRODUCER FIGURES: the derivatives of remainders use the Cauchy factors the consumer's lemmas are to
prove (kamx-hd11964): r / (1 - s) per slow derivative, r / (2 pi (rho_a - rho_b)) per angle derivative; the chi
remainders are estimated from the generators' top degree; the tails (1 - Pi_S) of a remainder are reported apart.

Usage: python3 -I tf_order2.py CELL.json GEN.json.gz OUT.json [--P=64] [--s=7/8] [--Kc=80] [--Kb=20] [--planets=0,1]
       [--samples=S.pkl] (the heaviest ramp and tail instances and the book, for `order2_probe.py`)
       [--zero-rem] (diagnostic: the input remainders of P, chi1, chi2 set to 0; the blocks' rounding radii kept)
       CELL.json from `tf_cell.py --plan=... --cell=K --R0=...` (the same R0 = 1/s^2), GEN from `prod2_hp.py --plan`.
Run under the 8 GB cap. Apache-2.0.
"""
import gzip
import json
import math
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tf_slice as TS  # noqa: E402

TM, JG = TS.TM, TS.JG
M, MONS, IDX, DEG = TS.M, TS.MONS, TS.IDX, TS.DEG
opt = TS.opt
TF = TS.TF


class Run2(TS.Run):
    """The slice's runner plus pins, ramps, slow derivatives, rescales, tails and brackets. Every model carries its
    strip index (0 = W.rho) and level (slow-variable rescales)."""

    def __init__(self, C, bk, st, rhos):
        super().__init__(C, bk, st)
        self.rhos = rhos
        self.tails = {}                       # name -> the (1 - Pi_S) remainder figure, reported apart
        self.count = {}
        self.samples = dict(ramp=None, tail=None)   # the heaviest instance of each new block kind

    def _n(self, kind, k=1):
        self.count[kind] = self.count.get(kind, 0) + k

    def tag(self, T, strip, level):
        T.strip, T.level = strip, level
        return T

    # ------------------------------------------------------------------------------------- pins
    def pin(self, A, name):
        C, B = self.C, self.C.B
        r = A.r0
        nodes = []
        for nd in A.nodes:
            r = B.upAdd(r, nd.r)
            if nd.x == (0, 0):
                nodes.append(TM.zero_node(C))
                continue
            for part in nd.x:
                for c in JG.unpack(C.Lb, part).values():
                    assert abs(c) < 2 ** self.bk.lb, "pin: digit above 2^lb"
            nodes.append(JG.Node(False, 2 ** self.bk.lb, C.P, nd.x, 0, C.pnorm(C.Lb, C.P, nd.x)))
        self._n("pin", sum(1 for nd in nodes if nd.x != (0, 0)))
        out = TF(name, nodes, r)
        return self.tag(out, A.strip, A.level)

    # ------------------------------------------------------------------------------------- derivatives
    def ramp(self, A, axis, name):
        """i k_axis on every coefficient of a pinned model (`tfDThOk`); the remainder by the angle Cauchy factor."""
        C, B = self.C, self.C.B
        assert all(nd.r == 0 for nd in A.nodes), "ramp of an unpinned model"
        nodes = []
        for nd in A.nodes:
            if nd.x == (0, 0):
                nodes.append(TM.zero_node(C))
                continue
            dre = JG.unpack(C.Lb, nd.x[0])
            dim = JG.unpack(C.Lb, nd.x[1])
            yre = {k: -k[axis] * c for k, c in dim.items() if k[axis]}
            yim = {k: k[axis] * c for k, c in dre.items() if k[axis]}
            for c in list(yre.values()) + list(yim.values()):
                assert abs(c) < 2 ** self.bk.lb, "ramp: digit above 2^lb"
            x = (JG.pack(C.Lb, yre), JG.pack(C.Lb, yim))
            nodes.append(JG.Node(False, 2 ** self.bk.lb, C.P, x, 0, C.pnorm(C.Lb, C.P, x)))
            sz = len(dre) + len(dim)
            if self.samples["ramp"] is None or sz > self.samples["ramp"][0]:
                self.samples["ramp"] = (sz, axis, nd.x, x, nodes[-1].nb, A.name)
        self._n("ramp", sum(1 for nd in nodes if nd.x != (0, 0)))
        s0, s1 = self.rhos[A.strip], self.rhos[A.strip + 1]
        r = B.upMul(A.r0, B.ofRatUp(1 / (2 * F(314159, 100000) * (s0 - s1)))) if A.r0 else 0
        out = TF(name, nodes, r)
        return self.tag(out, A.strip + 1, A.level)

    def dU(self, A, j, s, name):
        """d/dv_j at s v (`TFPin.dU_of_remZ`): node k' = (m_j + 1) s^|m| times node (m + e_j); remainder r / (1 - s)."""
        C, B, P = self.C, self.C.B, self.C.P
        assert all(nd.r == 0 for nd in A.nodes), "dU of an unpinned model"
        nodes = []
        for k in range(M):
            m = list(MONS[k])
            m[j] += 1
            src = IDX.get(tuple(m))
            if src is None or A.nodes[src].x == (0, 0):
                nodes.append(TM.zero_node(C))
                continue
            q = (MONS[k][j] + 1) * F(s) ** DEG[k]
            z = q * 2 ** P
            assert z.denominator == 1
            nodes.append(TM.tf_scalez(C, self.bk, int(z), A.nodes[src], self.st))
        self._n("dU", sum(1 for nd in nodes if nd.x != (0, 0)))
        r = B.upMul(A.r0, B.ofRatUp(1 / (1 - F(s))))
        return self.tag(TF(name, nodes, r), A.strip, A.level + 1)

    def rescale(self, A, s, name):
        """f(s v) (`TFModelS.rescale`): node k times s^|m_k|; the remainder unchanged."""
        C, P = self.C, self.C.P
        nodes = []
        for k in range(M):
            nd = A.nodes[k]
            if nd.x == (0, 0):
                nodes.append(TM.zero_node(C))
                continue
            z = F(s) ** DEG[k] * 2 ** P
            assert z.denominator == 1
            nodes.append(TM.tf_scalez(C, self.bk, int(z), nd, self.st) if DEG[k] else nd)
        self._n("rescale", sum(1 for k in range(M) if DEG[k] and A.nodes[k].x != (0, 0)))
        return self.tag(TF(name, nodes, A.r0), A.strip, A.level + 1)

    def tail(self, A, Kc, Kb, name):
        """(1 - Pi_S) on a pinned model (`tfTailOk`: the input minus its restriction to |k_c| <= Kc, |k_b| <= Kb).
        The remainder of the tail of the remainder is reported apart (`self.tails`)."""
        C = self.C
        assert all(nd.r == 0 for nd in A.nodes)
        nodes = []
        for nd in A.nodes:
            if nd.x == (0, 0):
                nodes.append(TM.zero_node(C))
                continue
            parts = []
            for part in nd.x:
                d = JG.unpack(C.Lb, part)
                parts.append(JG.pack(C.Lb, {k: c for k, c in d.items() if abs(k[0]) > Kc or abs(k[1]) > Kb}))
            x = tuple(parts)
            nodes.append(JG.Node(False, 2 ** self.bk.lb, C.P, x, 0, C.pnorm(C.Lb, C.P, x)) if x != (0, 0)
                         else TM.zero_node(C))
            sz = sum(len(JG.unpack(C.Lb, p_)) for p_ in nd.x)
            if self.samples["tail"] is None or sz > self.samples["tail"][0]:
                self.samples["tail"] = (sz, Kc, Kb, nd.x, x, nodes[-1].nb, A.name)
        self._n("tail", sum(1 for nd in A.nodes if nd.x != (0, 0)))
        self.tails[name] = A.r0
        out = TF(name, nodes, 0)           # the polynomial part; the remainder's tail is reported apart
        return self.tag(out, A.strip, A.level)

    # ------------------------------------------------------------------------------------- algebra
    def mul2(self, A, B_, name):
        out = self.mul(A, B_, name)
        self._n("mul")
        return self.tag(out, max(A.strip, B_.strip), A.level)

    def add2(self, A, B_, name):
        out = self.add(A, B_, name)
        return self.tag(out, max(A.strip, B_.strip), A.level)

    def neg(self, A, name):
        out = self.affz(A, 0, True, name)
        return self.tag(out, A.strip, A.level)

    def scaleq(self, A, c, name):
        """(z/2^P) A with z = round(c 2^P); the rounding |c - z/2^P| sup|A| into the remainder (`perturb`)."""
        C, B, P = self.C, self.C.B, self.C.P
        z = round(F(c) * 2 ** P)
        out = self.scalez(A, z, name)
        err = abs(F(c) - F(z, 2 ** P))
        out.r0 = B.upAdd(out.r0, B.upMul(B.ofRatUp(err), TM.tf_sup(C, A.nodes, A.r0)))
        return self.tag(out, A.strip, A.level)

    def bracket(self, a, b, cs, name):
        """{A, B} from the level's derivative models a, b (dicts lc, lb, u0..u5) and the four constants cs
        (Lam_c, Lam_b, (xi_c, eta_c), (u_r, u_t))."""
        pairs = (("lc", "u0", cs[0]), ("lb", "u1", cs[1]), ("u2", "u3", cs[2]), ("u4", "u5", cs[3]))
        acc = None
        for p, q, c in pairs:
            t1 = self.mul2(a[p], b[q], "%s_%s%s" % (name, p, q))
            t2 = self.mul2(a[q], b[p], "%s_%s%s" % (name, q, p))
            d = self.add2(t1, self.neg(t2, "%s_m%s%s" % (name, q, p)), "%s_d%s" % (name, p))
            d = self.scaleq(d, c, "%s_c%s" % (name, p))
            acc = d if acc is None else self.add2(acc, d, "%s_s%s" % (name, p))
        acc.name = name
        return acc

    def ders(self, A, s, name):
        """The derivative models of a level-l model at level l+1: lc, lb (ramp, then rescale) and u0..u5 (dU)."""
        Ap = A if all(nd.r == 0 for nd in A.nodes) else self.pin(A, name + "_pin")
        out = {}
        for ax, key in ((0, "lc"), (1, "lb")):
            out[key] = self.rescale(self.ramp(Ap, ax, "%s_L%d" % (name, ax)), s, "%s_%s" % (name, key))
        for j in range(6):
            out["u%d" % j] = self.dU(Ap, j, s, "%s_u%d" % (name, j))
        return out

    def bound(self, A, s):
        C = self.C
        return F(TM.tf_bound(C, DEG, A.nodes, A.r0, s), 2 ** C.P)


# -------------------------------------------------------------------------------------------------- generators
KMAX = [10 ** 9, 10 ** 9]


def load_gen(path, name, P, R0, D):
    """A generator (`prod2_hp.py` output, keys monomial -> {(k_c, k_b): (re, im)} at 2^OUTB, the half plane) in the
    base variable v0 = u / R0: coefficient of u^m times R0^|m|, rounded to 2^P. Degree <= D kept; the l1 norm of the
    top stored degree (> D) is returned for the remainder estimate."""
    with gzip.open(path, "rt") as fh:
        res = json.load(fh)
    OUTB = res["OUTB"]
    keep, top = {}, 0.0
    for mk, ent in res[name].items():
        mon = tuple(int(x) for x in mk.split(","))
        dg = sum(mon)
        fac = F(R0) ** dg
        if dg > D:
            top += sum((2 if (kk != "0,0") else 1) * math.hypot(re, im) for kk, (re, im) in ent.items()) \
                * float(fac) / 2 ** OUTB
            continue
        box = {}
        for kk, (re, im) in ent.items():
            kc, kb = map(int, kk.split(","))
            if abs(kc) > KMAX[0] or abs(kb) > KMAX[1]:
                continue
            r = round(F(re) * fac * 2 ** P / 2 ** OUTB)
            i = round(F(im) * fac * 2 ** P / 2 ** OUTB)
            if r or i:
                box[(kc, kb)] = (r, i)
                box[(-kc, -kb)] = (r, -i)
        keep[mon] = box
    return keep, top, res


def gen_model(C, bk, data, name, r_est):
    nodes = []
    for k in range(M):
        d = data.get(MONS[k])
        if not d:
            nodes.append(TM.zero_node(C))
            continue
        x = (JG.pack(C.Lb, {kk: v[0] for kk, v in d.items()}), JG.pack(C.Lb, {kk: v[1] for kk, v in d.items()}))
        nodes.append(JG.Node(False, 2 ** bk.lb, C.P, x, 0, C.pnorm(C.Lb, C.P, x)))
    return TF(name, nodes, C.B.ofRatUp(F(r_est)))


# -------------------------------------------------------------------------------------------------- the program
def program(R, Pm, X1, X2, consts, s, Kc, Kb, planets):
    """The five terms and F - Lam per planet. Pm, X1, X2: level-0 models (Pm pinned below)."""
    out = {}
    P0 = R.pin(Pm, "P")
    r1 = R.tail(P0, Kc, Kb, "r1")
    A2 = R.add2(R.scaleq(P0, F(1, 2), "Ph"), R.scaleq(r1, F(1, 2), "r1h"), "PmS")   # P - Pi_S P / 2
    dX1, dP, dA2 = R.ders(X1, s, "X1"), R.ders(P0, s, "P"), R.ders(A2, s, "A2")
    lev1 = consts(1)
    G2 = R.bracket(dA2, dX1, lev1, "G2")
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
        T2 = R.ramp(r2, i, "T2%s" % nm)
        T5 = R.bracket(R.ders(R.pin(B1, "B1%sp" % nm), s, "B1%s" % nm), dP1, consts(2), "T5%s" % nm)
        # F - Lam = D chi1 + D chi2 - B1/2 at level 1
        D1r, D2r = R.rescale(D1, s, "D%sX1r" % nm), R.rescale(D2, s, "D%sX2r" % nm)
        FL = R.add2(R.add2(D1r, D2r, "D12%s" % nm), R.scaleq(B1, F(-1, 2), "B1h%s" % nm), "FL%s" % nm)
        s2 = F(s) ** 2
        th = R.rhos
        a1 = R.bound(Dr1, s2)
        a2 = R.bound(T2, F(s))
        a3, a4, a5 = R.bound(T3, F(s)), R.bound(T4, F(s)), R.bound(T5, F(1))
        fl = R.bound(FL, F(s))
        cf = 1 / (2 * 3.14159 * float(th[0] - th[1]))
        nS = (2 * Kc + 1) * (2 * Kb + 1)
        tail1 = cf * (1 + nS) * float(F(R.tails["r1"], 2 ** R.C.P))
        tail2 = cf * (1 + nS) * float(F(R.tails["r2"], 2 ** R.C.P))
        out[nm] = dict(a1=float(a1), a2=float(a2), a3=float(a3), a4=float(a4), a5=float(a5),
                       eta=float(a1 + a2 + a3 + a4 + a5 / 2), FL_sup=float(fl),
                       tail_rem_T1=tail1, tail_rem_T2=tail2,
                       rem=dict(T3=float(F(T3.r0, 2 ** R.C.P)), T4=float(F(T4.r0, 2 ** R.C.P)),
                                T5=float(F(T5.r0, 2 ** R.C.P)), FL=float(F(FL.r0, 2 ** R.C.P))))
        print(nm, json.dumps(out[nm]), flush=True)
    return out


def main():
    cell = json.load(open(sys.argv[1]))
    gen_path, out_path = sys.argv[2], sys.argv[3]
    P, Q = int(opt("P", "64")), int(opt("Q", "20"))
    s = F(opt("s", "7/8"))
    R0 = 1 / s ** 2
    assert F(cell.get("R0", "1")) == R0, "the cell data must be expanded at R0 = 1/s^2"
    Kc, Kb = int(opt("Kc", "80")), int(opt("Kb", "20"))
    planets = [int(x) for x in opt("planets", "0,1").split(",")]
    rho, ww = F(opt("rho", "1/1000")), F(opt("w", "1007/1000"))
    rhos = [rho * (4 - k) / 4 for k in range(4)] + [F(0)]
    K0, K1 = cell["c"]["K"], cell["b"]["K"]
    LB, WP = int(opt("lb", "70")), int(opt("width", "224"))
    newton = int(opt("newton", "3"))
    t0 = time.time()
    C = TM.Ctx(ww, WP, K0, K1, P, Q)
    st = dict(lb=0, aW=0, aB=0, smax=P)
    bk = JG.Book(lb=LB, aW=2 ** (WP - 60), aB=2 ** (WP - 60), smax=P, ls=WP - 58, lsb=WP - 58, off=C.off, w=WP,
                 P=P, q=Q)
    # the pair function f (the slice), then P = mu f
    L = TS.leaves(C, cell, P)
    for tf in L.values():
        for nd in tf.nodes:
            if nd.x != (0, 0):
                assert nd.A <= 2 ** LB
                nd.A = 2 ** LB
    nu_z = round(F(cell["nu"][0]) * 2 ** P)
    R1, T = TS.slice_run(C, bk, st, L, K0, K1, newton, nu_z)
    fT = T["f"]
    nslice = len(R1.blocks)
    del L, T, R1                                         # free the slice's models
    T = dict(f=fT)
    KMAX[0], KMAX[1] = K0, K1
    t1 = time.time()
    print("slice %.1fs, f remainder %.3g" % (t1 - t0, float(F(T["f"].r0, 2 ** P))), flush=True)
    R = Run2(C, bk, st, rhos)
    mu = F(cell["mu"])
    Pm = R.tag(R.scaleq(R.tag(T["f"], 0, 0), mu, "Pmu"), 0, 0)
    # the generators in v0, degree <= 3
    g1, top1, res = load_gen(gen_path, "chi1", P, R0, TS.D)
    g2, _, _ = load_gen(gen_path, "chi2", P, R0, TS.D)
    # remainder estimates: chi1 from its stored degree-4 part (times 2); chi2 from the degree-3/degree-2 ratio
    n2 = [0.0] * 4
    for mon, box in g2.items():
        n2[sum(mon)] += sum(math.hypot(*v) for v in box.values()) / 2 ** P
    q2 = n2[3] / n2[2] if n2[2] else 0.5
    r_chi1 = 2 * top1
    r_chi2 = 2 * n2[3] * q2 / max(1e-300, 1 - q2) if q2 < 1 else float("inf")
    if "--zero-rem" in sys.argv:                      # diagnostic: the polynomial parts only (rounding radii kept)
        r_chi1 = r_chi2 = 0.0
        Pm.r0 = 0
    X1 = R.tag(gen_model(C, bk, g1, "X1", r_chi1), 0, 0)
    X2 = R.tag(gen_model(C, bk, g2, "X2", r_chi2), 0, 0)
    h = [F(x) for x in res["cell"]["h"]] if "cell" in res and "h" in res["cell"] else None
    hc = [F(x) for x in cell["hq"]]                        # the cell's own half-widths (before R0)
    if h is not None and h != hc:
        print("WARNING: generator and chart half-widths differ", h, hc, flush=True)

    def consts(level):
        """The bracket constants at a level: d/dLam_j = (R0 h_j s^(l-1))^-1 d/dv_(l) at level l >= 1."""
        f = R0 * s ** (level - 1)
        return [1 / (f * hc[0]), 1 / (f * hc[1]), 1 / (f * f * hc[2] * hc[3]), 1 / (f * f * hc[4] * hc[5])]

    res_terms = program(R, Pm, X1, X2, consts, s, Kc, Kb, planets)
    t2 = time.time()
    aC = max(2 ** P, nu_z)
    st["lb"] = LB
    fb = TM.book_of(C, st, aC)
    summ = dict(cell=cell.get("plan_cell"), K=[K0, K1], P=P, s=str(s), R0=str(R0), rhos=[str(x) for x in rhos],
                width_needed=fb.w, width=WP, lb=LB, M=M, r_chi1=r_chi1, r_chi2=r_chi2,
                r_f=float(F(T["f"].r0, 2 ** P)), r_P=float(F(Pm.r0, 2 ** P)), terms=res_terms,
                counts=R.count, blocks=len(R.blocks), slice_blocks=nslice, slice_s=t1 - t0, program_s=t2 - t1)
    json.dump(summ, open(out_path, "w"), indent=1)
    if opt("samples", ""):
        import pickle
        with open(opt("samples", ""), "wb") as fh:
            pickle.dump(dict(samples=R.samples, book=fb.__dict__, K=[K0, K1], P=P, Q=Q, rho=rho, w=ww, WP=WP, LB=LB,
                             kinds={k: sum(1 for b in R.blocks if b[0] == k) for k in set(b[0] for b in R.blocks)}),
                        fh)
    print(json.dumps(summ, indent=1))


if __name__ == "__main__":
    main()
