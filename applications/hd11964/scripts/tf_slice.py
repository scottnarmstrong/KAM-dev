#!/usr/bin/env python3
"""HD11964 phase 2 (HD-LAYER): the pair function f of one order-2 cell as Taylor x Fourier kernel blocks (untrusted
tooling; the kernel re-checks every block it is given).

Reads `tf_cell.py`'s chart data of one cell (e_c = 0.6, design section 8) and computes, with the bit-exact mirror
`scripts/packed_tf/tfmirror.py` of `KAM/CertificateSharp/PackedTF/Block.lean`, the disturbing function

    f = |p_c + p_b|^2 / 2 - nu_c nu_b / |q_c - q_b|            (design 6.3; `normal_form.disturbing`)

as a Taylor x Fourier model in the six normalised slow variables (degree D = 3, M = 84 monomials) on the box
|k_c| <= Kc, |k_b| <= Kb, at scale 2^P:
  - leaves (given, not kernel-checked here: the Kepler witness is not built): dx = q_cx - q_bx, dy, Px = p_cx + p_bx,
    Py, from the chart data, rounded to 2^P; their radii (rounding, Fourier tail) and Taylor remainders are
    producer estimates;
  - kernel blocks: the truncated products dx^2, dy^2, Px^2, Py^2, S S, S Y (`tfCoefOk` per output coefficient,
    `tfRadOk` with the table checks `partOk`, `pgOk` per product); the sums r2 = dx^2 + dy^2, kin = Px^2 + Py^2
    (`tfAddOk`); sqrt(r2) on the candidate S (`tfSqrtOk`, with r2 - cA, S - cS, S^2 - r2 by `tfAffZOk`/`tfAddOk`);
    1/sqrt(r2) on the candidate Y (`tfInvOk`, with 1 - S Y by `tfAffZOk`); f~ = kin/2 - nu~ Y (`tfScaleZOk`,
    `tfAddOk`; nu~ is nu_c rounded to 2^-P, its error goes into the final remainder); the candidates' `boxOk`;
    the per-cell bound sup |f~| <= eta (`tfBoundOk`).
The candidates S, Y: float64 jets on a grid, then exact Newton steps in the mirror's arithmetic.

Writes one probe per process (grouped under a node and heavy-step budget) into OUT/, the plan OUT/plan.json, and the
one-ulp attack probes (`= false`). Usage:
  python3 -I tf_slice.py CELL.json OUT [--rho=1/1000] [--w=1007/1000] [--P=128] [--Q=20] [--nodes=18] [--pairs=8]
Run under the 8 GB cap. Apache-2.0.
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as F

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "scripts", "packed_tf"))
import tfmirror as TM  # noqa: E402

JG = TM.JG
JG.pc_mul = TM.pc_mul          # GMP products in the reduce residuals of the jet-node mirror


def opt(name, default):
    return next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--%s=" % name)), default)


D, NV = 3, 6


def mons(nv, Dg):
    out = []
    for d in range(Dg + 1):
        def rec(prefix, left, k):
            if k == nv - 1:
                out.append(tuple(prefix + [left]))
                return
            for a in range(left, -1, -1):
                rec(prefix + [a], left - a, k + 1)
        rec([], d, 0)
    return out


MONS = mons(NV, D)
M = len(MONS)
IDX = {m: i for i, m in enumerate(MONS)}
DEG = [sum(m) for m in MONS]
CMAP = (0, 2, 3)            # planet c's variables (dLam, dxi, deta) in u
BMAP = (1, 4, 5)


class TF:
    """A Taylor x Fourier model: M coefficient nodes, the remainder r0 (CertFixed mantissa), zero flags, and the
    ledger keys of its nodes (name, k)."""

    def __init__(self, name, nodes, r0):
        self.name, self.nodes, self.r0 = name, nodes, r0
        self.zero = [nd.x == (0, 0) and nd.r == 0 and nd.nb == 0 for nd in nodes]


class Run:
    def __init__(self, C, bk, st):
        self.C, self.bk, self.st = C, bk, st
        self.blocks = []        # (kind, name, k, payload)

    # ------------------------------------------------------------------------------------------ products
    def mul(self, A, B, name):
        C = self.C
        pg = [[] for _ in range(M)]
        tl = []
        for i in range(M):
            for j in range(M):
                t = IDX.get(tuple(x + y for x, y in zip(MONS[i], MONS[j])))
                if t is not None and not A.zero[i] and not B.zero[j]:
                    pg[t].append((i, j))
                else:
                    tl.append((i, j))
        nodes = []
        for k in range(M):
            nd = TM.tf_coef(C, self.bk, [(A.nodes[i], B.nodes[j]) for i, j in pg[k]], self.st)
            nodes.append(nd)
            self.blocks.append(("coef", name, k, dict(A=A.name, B=B.name, pairs=pg[k])))
        r0 = TM.tf_rad(C, M, tl, A.nodes, B.nodes, A.r0, B.r0)
        out = TF(name, nodes, r0)
        self.blocks.append(("rad", name, None, dict(A=A.name, B=B.name, pg=pg, tl=tl)))
        return out

    def add(self, A, B, name):
        nodes = [TM.tf_add(self.C, self.bk, A.nodes[k], B.nodes[k], self.st) for k in range(M)]
        for k in range(M):
            self.blocks.append(("add", name, k, dict(A=A.name, B=B.name)))
        return TF(name, nodes, self.C.B.upAdd(A.r0, B.r0))

    def affz(self, A, z, neg, name):
        """z/2^P (at the constant monomial) plus or minus A."""
        nodes = []
        for k in range(M):
            nodes.append(TM.tf_affz(self.C, self.bk, z if k == 0 else 0, neg, A.nodes[k], self.st))
            self.blocks.append(("aff", name, k, dict(A=A.name, z=z if k == 0 else 0, neg=neg)))
        return TF(name, nodes, A.r0)

    def shift0(self, A, z, name):
        """A + z/2^P: only the constant monomial changes (the other nodes are A's own)."""
        nodes = list(A.nodes)
        nodes[0] = TM.tf_affz(self.C, self.bk, z, False, A.nodes[0], self.st)
        self.blocks.append(("aff", name, 0, dict(A=A.name, z=z, neg=False)))
        out = TF(name, nodes, A.r0)
        out.alias = {k: (A.name, k) for k in range(1, M)}
        return out

    def scalez(self, A, z, name):
        nodes = [TM.tf_scalez(self.C, self.bk, z, A.nodes[k], self.st) for k in range(M)]
        for k in range(M):
            self.blocks.append(("scale", name, k, dict(A=A.name, z=z)))
        B = self.C.B
        return TF(name, nodes, B.upMul(B.ofRatUp(F(abs(z), 2 ** self.C.P)), A.r0))


# -------------------------------------------------------------------------------------------------- leaves
def leaves(C, cell, P):
    """dx, dy, Px, Py from the chart data (given leaves)."""
    FB = cell["FB"]
    wf = float(C.W)

    def coef(planet, fname, mon3, axis, sign):
        data = planet["funcs"][fname][",".join(map(str, mon3))]
        out = {}
        for k, (re, im) in enumerate(data):
            for kk, r_, i_ in ((k, re, im), (-k, re, -im)) if k else ((0, re, im),):
                key = (kk, 0) if axis == 0 else (0, kk)
                out[key] = (sign * r_, sign * i_)
        return out

    def tail(planet, fname, mon3):
        """Producer estimate of the weighted Fourier tail beyond K (geometric continuation of the last 20 modes,
        times 4), in units of the function."""
        data = planet["funcs"][fname][",".join(map(str, mon3))]
        K = len(data) - 1
        a = [math.hypot(x[0], x[1]) / 2 ** FB for x in data]
        if a[K] == 0:
            return 0.0
        m = min(20, K - 1)
        q = max(min((a[K] / a[K - m]) ** (1 / m) * wf, 0.95), 1e-3) if a[K - m] else 0.5
        return 4 * 2 * a[K] * wf ** K * q / (1 - q)

    def taylor_rem(planet, fname):
        """Producer estimate of the Taylor remainder beyond degree 3 on D(1): the weighted l1 norm of the degree-4
        coefficients, times 2."""
        s = 0.0
        for mon in planet["mons"]:
            if sum(mon) == 4:
                data = planet["funcs"][fname][",".join(map(str, mon))]
                s += sum((2 if k else 1) * math.hypot(x[0], x[1]) / 2 ** FB * wf ** k for k, x in enumerate(data))
        return 2 * s

    out = {}
    spec = dict(dx=(("c", "qx", 1), ("b", "qx", -1)), dy=(("c", "qy", 1), ("b", "qy", -1)),
                Px=(("c", "px", 1), ("b", "px", 1)), Py=(("c", "py", 1), ("b", "py", 1)))
    sh = FB - P
    for name, parts in spec.items():
        nodes = []
        r0 = 0.0
        for k6, m6 in enumerate(MONS):
            d = {}
            rad = 0.0
            for pl, fname, sign in parts:
                planet = cell[pl]
                vmap = CMAP if pl == "c" else BMAP
                if any(m6[j] for j in range(NV) if j not in vmap):
                    continue
                mon3 = tuple(m6[j] for j in vmap)
                for key, (re, im) in coef(planet, fname, mon3, 0 if pl == "c" else 1, sign).items():
                    a, b = d.get(key, (0, 0))
                    d[key] = (a + re, b + im)
                rad += tail(planet, fname, mon3)
            if not d:
                nodes.append(JG.Node(False, 1, P, (0, 0), 0, 0))
                continue
            mre = {k: (v[0] + (1 << (sh - 1))) >> sh for k, v in d.items()}
            mim = {k: (v[1] + (1 << (sh - 1))) >> sh for k, v in d.items()}
            x = (JG.pack(C.Lb, mre), JG.pack(C.Lb, mim))
            rnd = 2 * sum(wf ** (abs(k[0]) + abs(k[1])) for k in d) * 2.0 ** (-P - 1)
            r = C.B.ofRatUp(F(rad + rnd) * F(11, 10))
            A_ = 1 << max(max(abs(v) for v in list(mre.values()) + list(mim.values())).bit_length(), 1)
            nodes.append(JG.Node(False, A_, P, x, r, C.pnorm(C.Lb, P, x)))
        for pl, fname, sign in parts:
            r0 += taylor_rem(cell[pl], fname)
        out[name] = TF(name, nodes, C.B.ofRatUp(F(r0)))
    return out


# -------------------------------------------------------------------------------------------------- candidates
def grid_eval(C, A, N0, N1):
    """The coefficient nodes of A as float64 values on an N0 x N1 grid of the angles: array (M, N0, N1)."""
    P = C.P
    out = np.zeros((M, N0, N1))
    for k, nd in enumerate(A.nodes):
        if nd.x == (0, 0):
            continue
        Z = np.zeros((N0, N1), complex)
        for part, fac in ((0, 1.0), (1, 1j)):
            for key, c in JG.unpack(C.Lb, nd.x[part]).items():
                Z[key[0] % N0, key[1] % N1] += fac * c / 2.0 ** (nd.e)
        out[k] = np.real(np.fft.ifft2(Z) * N0 * N1)
    return out


def jet_mul(a, b):
    out = np.zeros_like(a)
    for i in range(M):
        for j in range(M):
            t = IDX.get(tuple(x + y for x, y in zip(MONS[i], MONS[j])))
            if t is not None:
                out[t] += a[i] * b[j]
    return out


def jet_series(a, coefs):
    d = a.copy()
    d[0] = 0
    out = np.zeros_like(a)
    out[0] = coefs[0]
    p = np.zeros_like(a)
    p[0] = 1
    for k in range(1, D + 1):
        p = jet_mul(p, d)
        out += p * coefs[k]
    return out


def to_nodes(C, bk, G, K0, K1):
    """float64 grid jets -> candidate box nodes (`jCand`: radius 0, norm bound by `pnorm`)."""
    P = C.P
    N0, N1 = G.shape[1], G.shape[2]
    nodes = []
    for k in range(M):
        Z = np.fft.fft2(G[k]) / (N0 * N1)
        dre, dim = {}, {}
        for k0 in range(-K0, K0 + 1):
            for k1 in range(-K1, K1 + 1):
                c = Z[k0 % N0, k1 % N1]
                a, b = int(round(c.real * 2.0 ** P)), int(round(c.imag * 2.0 ** P))
                if a:
                    dre[(k0, k1)] = a
                if b:
                    dim[(k0, k1)] = b
        x = (JG.pack(C.Lb, dre), JG.pack(C.Lb, dim))
        nodes.append(JG.Node(False, 2 ** bk.lb, P, x, 0, C.pnorm(C.Lb, P, x)))
    return nodes


def as_cand(C, bk, nodes):
    """Round a model's coefficients to candidate nodes (`jCand` shape) at the book's load."""
    return [JG.Node(False, 2 ** bk.lb, C.P, nd.x, 0, C.pnorm(C.Lb, C.P, nd.x)) for nd in nodes]


def candidates(C, bk, st, r2, K0, K1, newton):
    """S ~ sqrt(r2), Y ~ 1/S: float64 jets on a grid, then exact Newton steps (the mirror's own products)."""
    N0, N1 = 4 * K0 + 4, 4 * K1 + 4
    G = grid_eval(C, r2, N0, N1)
    a0 = G[0]
    co = [np.sqrt(a0)]
    b = 1.0
    for k in range(1, D + 1):
        b = b * (0.5 - (k - 1)) / k
        co.append(b * a0 ** (0.5 - k))
    S = jet_series(G, co)
    s0 = S[0]
    Y = jet_series(S, [(-1) ** k / s0 ** (k + 1) for k in range(D + 1)])
    Sc = TF("S", to_nodes(C, bk, S, K0, K1), 0)
    Yc = TF("Y", to_nodes(C, bk, Y, K0, K1), 0)
    R = Run(C, bk, st)
    half = 2 ** (C.P - 1)
    for it in range(newton):
        t0 = time.time()
        SY = R.mul(Sc, Yc, "_SY")
        E = R.affz(SY, 2 ** C.P, True, "_E")            # 1 - S Y
        Yn = R.add(Yc, R.mul(Yc, E, "_YE"), "_Yn")
        S2 = R.mul(Sc, Sc, "_S2")
        D2 = R.add(r2, R.affz(S2, 0, True, "_mS2"), "_D2")  # r2 - S^2
        Sn = R.add(Sc, R.scalez(R.mul(Yc, D2, "_YD"), half, "_YDh"), "_Sn")
        Sc = TF("S", as_cand(C, bk, Sn.nodes), 0)
        Yc = TF("Y", as_cand(C, bk, Yn.nodes), 0)
        print("newton %d: %.1fs" % (it, time.time() - t0), flush=True)
    return Sc, Yc


# -------------------------------------------------------------------------------------------------- the slice
def slice_run(C, bk, st, L, K0, K1, newton, nu_z):
    R = Run(C, bk, st)
    dx2 = R.mul(L["dx"], L["dx"], "dx2")
    dy2 = R.mul(L["dy"], L["dy"], "dy2")
    Px2 = R.mul(L["Px"], L["Px"], "Px2")
    Py2 = R.mul(L["Py"], L["Py"], "Py2")
    r2 = R.add(dx2, dy2, "r2")
    kin = R.add(Px2, Py2, "kin")
    S, Y = candidates(C, bk, st, r2, K0, K1, newton)
    R.cands = (S, Y)
    for k in range(M):
        R.blocks.append(("cand", "S", k, {}))
        R.blocks.append(("cand", "Y", k, {}))
    P = C.P
    # sqrt(r2) on S
    cA, c1, cS, s0 = F(10), F(155, 16), F(13, 4), F(1, 2)
    rA = R.shift0(r2, -int(cA * 2 ** P), "r2mA")
    Sm = R.shift0(S, -int(cS * 2 ** P), "SmS")
    SS = R.mul(S, S, "SS")
    mr2 = R.affz(r2, 0, True, "mr2")
    E2 = R.add(SS, mr2, "E2")
    for nm, tf in (("r2-cA", rA), ("S-cS", Sm), ("S^2-r2", E2)):
        print("sup %s = %.6g" % (nm, float(F(TM.tf_sup(C, tf.nodes, tf.r0), 2 ** P))), flush=True)
    rs = TM.tf_sqrt_out(C, rA.nodes, rA.r0, Sm.nodes, Sm.r0, E2.nodes, E2.r0, cA, c1, cS, s0)
    R.blocks.append(("sqrt", "s", None, dict(A="r2mA", S="SmS", E="E2", cA=cA, c1=c1, cS=cS, s0=s0, out=rs)))
    s_tf = TF("s", S.nodes, rs)
    s_tf.alias = {k: ("S", k) for k in range(M)}
    # 1/s on Y
    SYp = R.mul(s_tf, Y, "SYp")
    E1 = R.affz(SYp, 2 ** P, True, "E1")
    c = F(1, 2)
    ri = TM.tf_inv_out(C, E1.nodes, E1.r0, Y.nodes, c)
    R.blocks.append(("inv", "y", None, dict(E="E1", Y="Y", c=c, out=ri)))
    y_tf = TF("y", Y.nodes, ri)
    y_tf.alias = {k: ("Y", k) for k in range(M)}
    # f~ = kin/2 - nu~ y
    kh = R.scalez(kin, 2 ** (P - 1), "kinh")
    ny = R.scalez(y_tf, -nu_z, "nuy")
    f = R.add(kh, ny, "f")
    return R, dict(dx2=dx2, dy2=dy2, Px2=Px2, Py2=Py2, r2=r2, kin=kin, S=S, Y=Y, s=s_tf, y=y_tf, f=f, rA=rA,
                   Sm=Sm, SS=SS, mr2=mr2, E2=E2, SYp=SYp, E1=E1, kinh=kh, nuy=ny)


# -------------------------------------------------------------------------------------------------- emission
def node_lists(R, T, L):
    """Every model by name: leaves, slice models, candidates."""
    tfs = dict(L)
    tfs.update(T)
    return tfs


def lname(name, k):
    return "%s_%d" % (name.replace("_", ""), k)


def ph(nd):
    """A node with its packed value replaced by 0 (scalar blocks read only `r` and `nb`)."""
    return "⟨false, %d, %d, ⟨0, 0⟩, ⟨%d⟩, ⟨%d⟩⟩" % (nd.A, nd.e, nd.r, nd.nb)


def lean_list(items, per=4):
    rows = [", ".join(items[i:i + per]) for i in range(0, len(items), per)]
    return "[" + ",\n    ".join(rows) + "]"


class Writer:
    def __init__(self, C, bk, outdir, tfs, cands, gW):
        self.C, self.bk, self.outdir, self.tfs, self.cands, self.gW = C, bk, outdir, tfs, cands, gW
        self.plan = []
        self.cache = {}

    def src(self, name, k):
        """The node of model `name`, coefficient k, following shift aliases."""
        tf = self.tfs[name]
        al = getattr(tf, "alias", {})
        if k in al:
            return self.src(*al[k])
        return name, k, tf.nodes[k]

    def emit_node(self, E, seen, name, k):
        name, k, nd = self.src(name, k)
        ln = lname(name, k)
        if ln in seen:
            return ln
        seen.add(ln)
        if ln not in self.cache:
            n0 = len(E.defs)
            E.node(ln, nd, cand=name in ("S", "Y"))
            self.cache[ln] = E.defs[n0:]
        else:
            E.defs.extend(self.cache[ln])
        return ln

    def write(self, pname, doc, stmt, nodes_used, heavy, kind, extra=None):
        path = os.path.join(self.outdir, pname + ".lean")
        self.E.write(path, pname, doc, self.gW, self.bk, stmt)
        self.plan.append(dict(name=pname, kind=kind, nodes=nodes_used, heavy=heavy, **(extra or {})))

    def new(self):
        self.E = TM.Emit(self.C)
        self.seen = set()
        return self.E


def group(items, cost, cap_nodes, cap_heavy):
    """Greedy groups of consecutive items under a node and heavy-step budget; cost(item) = (node set, heavy)."""
    out, cur, nodes, hv = [], [], set(), 0
    for it in items:
        ns, h = cost(it)
        if cur and (len(nodes | ns) > cap_nodes or hv + h > cap_heavy):
            out.append(cur)
            cur, nodes, hv = [], set(), 0
        cur.append(it)
        nodes |= ns
        hv += h
    if cur:
        out.append(cur)
    return out


def emit_all(Wr, R, T, cap_nodes, cap_pairs, attacks):
    C, bk = Wr.C, Wr.bk
    BOOK = "jBookOk 2 gW jbk"
    blocks = R.blocks
    # product coefficient blocks, grouped per product
    prods = []
    for kind, name, k, pay in blocks:
        if kind == "coef":
            prods.append((name, k, pay))
    byprod = {}
    for name, k, pay in prods:
        byprod.setdefault(name, []).append((k, pay))
    nprobe = 0
    for name, items in byprod.items():
        nonempty = [(k, pay) for k, pay in items if pay["pairs"]]
        empty = [k for k, pay in items if not pay["pairs"]]

        def cost(it):
            k, pay = it
            ns = {("A", i) for i, _ in pay["pairs"]} | {("B", j) for _, j in pay["pairs"]} | {("O", k)}
            if pay["A"] == pay["B"]:
                ns = {("A", i) for i, _ in pay["pairs"]} | {("A", j) for _, j in pay["pairs"]} | {("O", k)}
            return ns, len(pay["pairs"])
        for gi, grp in enumerate(group(nonempty, cost, cap_nodes, cap_pairs)):
            E = Wr.new()
            conj = []
            for k, pay in grp:
                pairs = ["(%s, %s)" % (Wr.emit_node(E, Wr.seen, pay["A"], i), Wr.emit_node(E, Wr.seen, pay["B"], j))
                         for i, j in pay["pairs"]]
                out = Wr.emit_node(E, Wr.seen, name, k)
                conj.append("tfCoefOk 2 gW jbk\n      %s %s" % (lean_list(pairs, 3), out))
            stmt = "(%s &&\n      %s) = true" % (BOOK, " &&\n      ".join(conj))
            pn = "Coef_%s_%d" % (name, gi)
            Wr.write(pn, "Product `%s`, outputs %s." % (name, [k for k, _ in grp]), stmt, len(Wr.seen),
                     sum(len(p["pairs"]) for _, p in grp), "coef",
                     dict(prod=name, outputs=[k for k, _ in grp], pairs=sum(len(p["pairs"]) for _, p in grp)))
            nprobe += 1
            if attacks and name == "dx2" and gi == 0:
                k, pay = grp[0]
                nd = T[name].nodes[k]
                E2 = Wr.new()
                pairs = ["(%s, %s)" % (Wr.emit_node(E2, Wr.seen, pay["A"], i), Wr.emit_node(E2, Wr.seen, pay["B"], j))
                         for i, j in pay["pairs"]]
                bad = JG.Node(nd.u, nd.A, nd.e, nd.x, nd.r - 1, nd.nb)
                E2.node("bad", bad)
                stmt = "(%s &&\n      tfCoefOk 2 gW jbk %s bad) = false" % (BOOK, lean_list(pairs, 3))
                Wr.write("Attack_coef", "One-ulp attack: the export radius of `%s_%d` lowered by 2^-%d." % (
                    name, k, C.P), stmt, len(Wr.seen) + 1, len(pay["pairs"]), "attack")
        if empty:
            E = Wr.new()
            outs = [Wr.emit_node(E, Wr.seen, name, k) for k in empty]
            stmt = "(%s &&\n      %s) = true" % (BOOK, " &&\n      ".join("tfCoefOk 2 gW jbk [] %s" % o for o in outs))
            Wr.write("Coef_%s_empty" % name, "Product `%s`, the outputs with no pair." % name, stmt, len(outs), 0,
                     "coef0", dict(prod=name, outputs=empty, pairs=0))
    # linear blocks
    lin = [(kind, name, k, pay) for kind, name, k, pay in blocks if kind in ("add", "aff", "scale")]

    def lcost(it):
        kind, name, k, pay = it
        ns = {(pay["A"], k), (name, k)} | ({(pay["B"], k)} if kind == "add" else set())
        return ns, 1
    for gi, grp in enumerate(group(lin, lcost, cap_nodes, cap_pairs)):
        E = Wr.new()
        conj = []
        for kind, name, k, pay in grp:
            a = Wr.emit_node(E, Wr.seen, pay["A"], k)
            o = Wr.emit_node(E, Wr.seen, name, k)
            if kind == "add":
                conj.append("tfAddOk 2 gW jbk %s %s %s" % (a, Wr.emit_node(E, Wr.seen, pay["B"], k), o))
            elif kind == "aff":
                conj.append("tfAffZOk 2 gW jbk (%d) %s %s %s" % (pay["z"], "true" if pay["neg"] else "false", a, o))
            else:
                conj.append("tfScaleZOk 2 gW jbk (%d) %s %s" % (pay["z"], a, o))
        stmt = "(%s &&\n      %s) = true" % (BOOK, " &&\n      ".join(conj))
        Wr.write("Lin_%d" % gi, "Linear blocks %s." % sorted({(b[0], b[1]) for b in grp}), stmt, len(Wr.seen),
                 sum(1 for b in grp if b[0] == "scale"), "lin", dict(ops=len(grp)))
        if attacks and gi == 0:
            for kind, name, k, pay in grp:
                if kind == "scale":
                    break
    # candidates: boxOk of every coefficient (the jCand shape is in the node definitions)
    cand = [(name, k) for kind, name, k, pay in blocks if kind == "cand"]
    for gi in range(0, len(cand), cap_nodes):
        E = Wr.new()
        conj = []
        for name, k in cand[gi:gi + cap_nodes]:
            ln = Wr.emit_node(E, Wr.seen, name, k)
            conj.append("boxOk jbk.Lb jbk.lb %s.x.re && boxOk jbk.Lb jbk.lb %s.x.im" % (ln, ln))
        stmt = "(%s &&\n      %s) = true" % (BOOK, " &&\n      ".join(conj))
        Wr.write("Cand_%d" % (gi // cap_nodes), "Candidate boxes.", stmt, len(Wr.seen), 0, "cand")
    # remainder blocks (scalars; packed values replaced by 0) with the table checks
    for kind, name, k, pay in blocks:
        if kind != "rad":
            continue
        A, B = T[pay["A"]] if pay["A"] in T else Wr.tfs[pay["A"]], T[pay["B"]] if pay["B"] in T else Wr.tfs[pay["B"]]
        A = Wr.tfs[pay["A"]]
        B = Wr.tfs[pay["B"]]
        out = Wr.tfs[name].r0
        E = Wr.new()
        E.defs.append("def monsL : List (List ℕ) :=\n  %s\n" % lean_list(["[%s]" % ", ".join(map(str, m)) for m in MONS], 6))
        E.defs.append("def pgL : List (List (ℕ × ℕ)) :=\n  %s\n" % lean_list(
            [lean_list(["(%d, %d)" % p for p in pk], 6) for pk in pay["pg"]], 1))
        E.defs.append("def tl : List (ℕ × ℕ) :=\n  %s\n" % lean_list(["(%d, %d)" % p for p in pay["tl"]], 8))
        E.defs.append("def na : List (JNode LGF) :=\n  %s\n" % lean_list([ph(Wr.src(pay["A"], i)[2]) for i in range(M)], 1))
        E.defs.append("def nb : List (JNode LGF) :=\n  %s\n" % lean_list([ph(Wr.src(pay["B"], i)[2]) for i in range(M)], 1))
        for tag, val in (("ok", out), ("bad", out - 1)):
            if tag == "bad" and not (attacks and name == "dx2"):
                continue
            stmt = ("(partOk %d ((List.range %d).flatMap (fun k => pgL.getD k []) ++ tl) &&\n"
                    "      pgOk 6 %d (fun k => monsL.getD k []) (fun k => pgL.getD k []) &&\n"
                    "      tfRadOk %d tl na nb (⟨%d⟩ : LGF) (⟨%d⟩ : LGF) (⟨%d⟩ : LGF)) = %s"
                    % (M, M, M, M, A.r0, B.r0, val, "true" if tag == "ok" else "false"))
            Wr.write(("Rad_%s" % name) if tag == "ok" else "Attack_rad", "Remainder of the product `%s`%s." % (
                name, "" if tag == "ok" else " (one-ulp attack)"), stmt, 0, 0, "rad" if tag == "ok" else "attack")
    # the witnesses and the bound (scalars)
    for kind, name, k, pay in blocks:
        if kind == "sqrt":
            E = Wr.new()
            for nm in ("A", "S", "E"):
                tf = Wr.tfs[pay[nm]]
                E.defs.append("def n%s : List (JNode LGF) :=\n  %s\n" % (nm, lean_list(
                    [ph(Wr.src(pay[nm], i)[2]) for i in range(M)], 1)))
            rA, rS, rE = Wr.tfs[pay["A"]].r0, Wr.tfs[pay["S"]].r0, Wr.tfs[pay["E"]].r0
            for tag, val in (("ok", pay["out"]), ("bad", pay["out"] - 1)):
                stmt = ("tfSqrtOk %d nA (⟨%d⟩ : LGF) nS (⟨%d⟩ : LGF) nE (⟨%d⟩ : LGF)\n      %s %s %s %s (⟨%d⟩ : LGF) = %s"
                        % (M, rA, rS, rE, JG.q_lit(pay["cA"]), JG.q_lit(pay["c1"]), JG.q_lit(pay["cS"]), JG.q_lit(pay["s0"]), val,
                           "true" if tag == "ok" else "false"))
                if tag == "bad" and not attacks:
                    continue
                Wr.write("Sqrt" if tag == "ok" else "Attack_sqrt", "The sqrt witness.", stmt, 0, 0,
                         "wit" if tag == "ok" else "attack")
        if kind == "inv":
            E = Wr.new()
            for nm in ("E", "Y"):
                E.defs.append("def n%s : List (JNode LGF) :=\n  %s\n" % (nm, lean_list(
                    [ph(Wr.src(pay[nm], i)[2]) for i in range(M)], 1)))
            rE = Wr.tfs[pay["E"]].r0
            for tag, val in (("ok", pay["out"]), ("bad", pay["out"] - 1)):
                if tag == "bad" and not attacks:
                    continue
                stmt = "tfInvOk %d nE (⟨%d⟩ : LGF) nY %s (⟨%d⟩ : LGF) = %s" % (
                    M, rE, JG.q_lit(pay["c"]), val, "true" if tag == "ok" else "false")
                Wr.write("Inv" if tag == "ok" else "Attack_inv", "The inv witness.", stmt, 0, 0,
                         "wit" if tag == "ok" else "attack")


def main():
    cell = json.load(open(sys.argv[1]))
    outdir = sys.argv[2]
    os.makedirs(outdir, exist_ok=True)
    P, Q = int(opt("P", "128")), int(opt("Q", "20"))
    rho, ww = F(opt("rho", "1/1000")), F(opt("w", "1007/1000"))
    K0, K1 = cell["c"]["K"], cell["b"]["K"]
    newton = int(opt("newton", "3"))
    LB, WP = int(opt("lb", "134")), int(opt("width", "352"))
    cap_nodes, cap_pairs = int(opt("nodes", "18")), int(opt("pairs", "8"))
    nu_c = F(cell["nu"][0])
    nu_z = round(nu_c * 2 ** P)
    t0 = time.time()
    C = TM.Ctx(ww, WP, K0, K1, P, Q)
    st = dict(lb=0, aW=0, aB=0, smax=P)
    bk = JG.Book(lb=LB, aW=2 ** (WP - 60), aB=2 ** (WP - 60), smax=P, ls=WP - 58, lsb=WP - 58, off=C.off, w=WP,
                 P=P, q=Q)
    L = leaves(C, cell, P)
    for tf in L.values():
        for nd in tf.nodes:
            if nd.x != (0, 0):
                assert nd.A <= 2 ** LB
                nd.A = 2 ** LB
    R, T = slice_run(C, bk, st, L, K0, K1, newton, nu_z)
    print("slice %.1fs" % (time.time() - t0), flush=True)
    # the final book from the observed loads, at the same width
    aC = max(2 ** P, nu_z)
    st["lb"] = LB
    fb = TM.book_of(C, st, aC)
    print("book", {k: (v if not isinstance(v, int) or v < 2 ** 64 else "2^%.1f" % math.log2(v))
                   for k, v in fb.__dict__.items()}, flush=True)
    assert fb.w <= WP, "width %d needed" % fb.w
    fb.w = WP
    # all digits within the book's lb (boxOk), the window within the numeral cap
    assert WP * C.Lw.dl() <= 2 ** 24, "window above the numeral cap"
    tfs = {tf.name: tf for tf in list(L.values()) + list(T.values()) + list(R.cands)}
    gW = "def gW : CertWeight := ⟨%s, %s⟩\n" % (JG.q_lit(rho), JG.q_lit(ww))
    Wr = Writer(C, fb, outdir, tfs, R.cands, gW)
    # the final bound on f~ (whole polydisc s = 1): eta = the computed sup, rounded up at 2^-40
    degs = [DEG[k] for k in range(M)]
    sup = TM.tf_bound(C, degs, T["f"].nodes, T["f"].r0, 1)
    eta = F(-((-sup) >> (P - 40)), 2 ** 40)
    emit_all(Wr, R, T, cap_nodes, cap_pairs, "--attacks" in sys.argv)
    for tag, et in (("ok", eta), ("bad", F(sup - 1, 2 ** P))):
        E = Wr.new()
        E.defs.append("def monsL : List (List ℕ) :=\n  %s\n" % lean_list(["[%s]" % ", ".join(map(str, m)) for m in MONS], 6))
        E.defs.append("def nf : List (JNode LGF) :=\n  %s\n" % lean_list([ph(nd) for nd in T["f"].nodes], 1))
        stmt = "tfBoundOk 6 %d (fun k => monsL.getD k []) nf (⟨%d⟩ : LGF) (1 : ℚ) %s = %s" % (
            M, T["f"].r0, JG.q_lit(et), "true" if tag == "ok" else "false")
        Wr.write("Bound" if tag == "ok" else "Attack_bound", "The per-cell bound sup |f~| <= eta on T_rho x D(1).",
                 stmt, 0, 0, "bound" if tag == "ok" else "attack")
    # the book probe: the weight
    E = Wr.new()
    Wr.write("Book", "The book and the weight.", "(jBookOk 2 gW jbk && checkWeight gW 0 8) = true", 0, 0, "book")
    summ = dict(K=[K0, K1], P=P, Q=Q, rho=str(rho), w=str(ww), width=WP, lb=LB, M=M, D=D,
                book={k: str(v) for k, v in fb.__dict__.items()},
                radii={n: float(F(tf.r0, 2 ** P)) for n, tf in tfs.items()},
                f_sup=float(F(sup, 2 ** P)), eta=str(eta), nu_c_err=float(abs(nu_c - F(nu_z, 2 ** P))),
                probes=len(Wr.plan), seconds=time.time() - t0)
    json.dump(dict(summary=summ, plan=Wr.plan), open(os.path.join(outdir, "plan.json"), "w"), indent=1)
    print(json.dumps(summ, indent=1))


if __name__ == "__main__":
    main()
