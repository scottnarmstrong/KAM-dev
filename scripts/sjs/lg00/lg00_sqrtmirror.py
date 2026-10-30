#!/usr/bin/env python3
"""LG00-PREP: the `sqrt` primitive (D45, LOCK-SQRT) for the SO Python mirror, as an extension in this directory.

Untrusted tooling.  The SO mirror (scripts/spin_orbit/{adv_jet,toy_arith,sofx_model}.py, imported read-only and NOT
edited) has no `sqrt`.  `install()` adds it in this process only, by wrapping three module functions (the wrapped
modules call them through their globals, so nested expressions and every compose see the extension):
  * adv_jet.compile_: the jet node of `HamExpr.sqrt`, operation by operation as KAM/Certificate/Expr/DiffNodeSqrt.lean
    (`slpSqrtPre`: V = sqrt x, w = V^-1, w^2 = w w, w^3 = w w^2, w^5 = w^2 w^3; `slpSqrtTail`, `slpSqrtD3`) and
    `slpCross` (Expr/DiffNode.lean); dispatch as `slpCompile` (Expr/DiffCompile.lean);
  * toy_arith.ballStep: the ball of `SlpOp.sqrt` (Expr/BallSqrt.lean `ballSqrt`: r < re c, anchor s ~ sqrt(re c),
    R = |re c - s^2| + |im c| + r < s^2, ball (s, R/s)); no `ballRound`, like the mirror's other ball steps;
  * sofx_model.composeStep: the `.sqrt` step of `composeStep` (Expr/Compose.lean: the witness keyed by the slot
    number, `sqrtWitnessRadius` against the operand at degree 0 with `cfg.forWitness 3 slot`, slot model
    <0, W, r>) and `sqrtWitnessRadius` (Model/SqrtWitness.lean).
`wit.sqrtWit` is a list of (slot, (poly, anchor, margin)), as `Witnesses.sqrtWit`.

`sqrt_inv_witnesses` builds the witnesses of the LG00 jet's two square-root nodes along the certificate's embedding:
W_j ~ sqrt(1 + x_j) = sqrt(I_j / I_c,j), I_j = I_c,j + ell a_j(theta), and the reciprocal witnesses Q_j ~ 1/W_j of the
nodes' `inv`s.
"""
import os, sys, math
import numpy as np
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "scripts", "spin_orbit"))
import adv_jet as J            # noqa: E402  (read-only use)
import toy_arith as TA         # noqa: E402
import sofx_model as M         # noqa: E402
import hpfft                   # noqa: E402

TP = 2 * math.pi
_ORIG = {}


# ------------------------------------------------------------------------------------------------ jet node
def cross(A, i, j, k):
    P = J.pure
    return J.cadd(J.cadd(J.cmul(P(A.g2(i, j)), P(A.g1(k))), J.cmul(P(A.g1(j)), P(A.g2(i, k)))),
                  J.cmul(P(A.g1(i)), P(A.g2(j, k))))


def sqrt_pre(s, A):
    s0, _ = J.emit(s, ("sqrt", A.v))
    s1, w1 = J.emit(s0, ("inv", len(s)))
    s2, w2 = J.mulO(s1, w1, w1)
    s3, w3 = J.mulO(s2, w1, w2)
    s5, w5 = J.mulO(s3, w2, w3)
    return s5, w1, w3, w5


def sqrt_node(n, s, A):
    P, sc = J.pure, lambda q, c: J.cscale(F(q), F(0), 0, c)
    s5, w1, w3, w5 = sqrt_pre(s, A)
    c1 = lambda i: sc(F(1, 2), J.cmul(P(w1), P(A.g1(i))))
    c2 = lambda i, j: J.cadd(sc(F(1, 2), J.cmul(P(w1), P(A.g2(i, j)))),
                             sc(F(-1, 4), J.cmul(P(w3), J.cmul(P(A.g1(i)), P(A.g1(j))))))
    c3 = lambda i, j, k: J.cadd(
        sc(F(3, 8), J.cmul(P(w5), J.cmul(P(A.g1(i)), J.cmul(P(A.g1(j)), P(A.g1(k)))))),
        J.cadd(sc(F(-1, 4), J.cmul(P(w3), cross(A, i, j, k))), sc(F(1, 2), J.cmul(P(w1), P(A.g3(i, j, k))))))
    return J.finish(n, len(s), c1, c2, c3, s5)


def compile_(n, e, s):
    if e[0] == "sqrt":
        sa, A = J.compile_(n, e[1], s)
        return sqrt_node(n, sa, A)
    return _ORIG["compile_"](n, e, s)


# ------------------------------------------------------------------------------------------------ ball step
def sqrt_anchor(x, bits=200):
    """a positive dyadic ~ sqrt(x) (only its positivity matters for soundness)."""
    e = bits - (x.numerator.bit_length() - x.denominator.bit_length()) // 2
    return F(math.isqrt((x.numerator << (2 * e)) // x.denominator) + 1, 1 << e) if e >= 0 else \
        F(math.isqrt(int(x)) + 1)


def ball_sqrt(c, r):
    (re, im) = c
    if not r < re:
        return None
    s = sqrt_anchor(F(re))
    R = abs(re - s * s) + abs(im) + r
    if 0 < s and R < s * s:
        return ((s, F(0)), R / s)
    return None


def ballStep(n, wH, centre, radius, taylorN, acc, op):
    if op[0] == "S":
        c, r = acc[op[1]] if op[1] < len(acc) else TA.BALL_ZERO
        return ball_sqrt(c, r)
    return _ORIG["ballStep"](n, wH, centre, radius, taylorN, acc, op)


# ------------------------------------------------------------------------------------------------ compose step
def sqrtWitnessRadius(B, n, W, cfg, g, S, info=None):
    poly, anchor, margin = S
    anchor, margin = F(anchor), F(margin)
    if not (0 <= margin < anchor):
        return None
    Wm = M.Model(0, poly, B.ofInt(0))
    ad = M.supBound(B, W, M.model_add(B, W, Wm, M.constModel(B, n, -anchor, F(0), 0)))
    rd = M.supBound(B, W, M.model_add(B, W, g, M.constModel(B, n, -(anchor * anchor), F(0), 0)))
    if info is not None:
        info.update(anchorDiff=ad, radicandDiff=rd)
    if not (B.ble(ad, B.ofRatDown(margin)) and B.blt(rd, B.ofRatDown(anchor * anchor))):
        return None
    res = M.model_add(B, W, g, M.model_mul(B, W, cfg, (3,), M.constModel(B, n, F(-1), F(0), 0),
                                          M.model_mul(B, W, cfg, (3,), Wm, Wm)))
    rs = M.supBound(B, W, res)
    if info is not None:
        info.update(residual=rs)
    return B.upMul(rs, B.ofRatUp(1 / (anchor - margin)))


def composeStep(B, n, K, wit, W, cfg, pe, st, op):
    if op[0] == "sqrt":
        slot = len(st.slots)
        e = next((x for x in getattr(wit, "sqrtWit", []) if x[0] == slot), None)
        if e is None:
            return None
        inf = {}
        r = sqrtWitnessRadius(B, n, W, cfg.forWitness(3, slot), M.toDeg(B, W, pe, 0, st.slot(B, W, op[1])[0]),
                              e[1], inf)
        st.info.setdefault("sqrtWit", []).append((slot, r, inf))
        if r is None:
            return None
        st.push(B, W, M.Model(0, e[1][0], r))
        return st
    if op[0] == "inv":
        r = _ORIG["composeStep"](B, n, K, wit, W, cfg, pe, st, op)
        if r is not None:
            st.info.setdefault("invWit", []).append((len(st.slots) - 1, st.slots[-1][0].rad))
        return r
    return _ORIG["composeStep"](B, n, K, wit, W, cfg, pe, st, op)


def install():
    if _ORIG:
        return
    _ORIG.update(compile_=J.compile_, ballStep=TA.ballStep, composeStep=M.composeStep)
    J.compile_, TA.ballStep, M.composeStep = compile_, ballStep, composeStep


# ------------------------------------------------------------------------------------------------ witnesses
def sqrt_inv_witnesses(B, T, mask, rho, digits, mant, Ic):
    """For j = 1, 2: W_j ~ sqrt(1 + x_j) = sqrt(I_j / I_c,j) and Q_j ~ 1/W_j along the embedding's actions (the kept
    set `mask` of the 520-bit torus T; I_j = I0_j + v_j), at 2^-P on the N x N grid (exact integer square roots and
    divisions), FFT, coefficients above 10^-digits of the largest weighted one, mantissas by `mant`.
    Returns ([W_1, W_2], [Q_1, Q_2], stats)."""
    N, P = T.N, T.P
    w = np.exp(TP * rho * (np.abs(T.k1) + np.abs(T.k2)))
    amp = np.vectorize(lambda x: abs(float(F(int(x), 1 << P))), otypes=[float])
    Ws, Qs, st = [], [], {}
    for j in range(2):
        re = np.where(mask, T.V[j][0], 0).astype(object)
        im = np.where(mask, T.V[j][1], 0).astype(object)
        re[0, 0] = 0
        im[0, 0] = 0
        gr, _ = hpfft.fft2(re, im, +1)
        I = int(T.I0[j]) + gr
        y = np.vectorize(lambda v: (v * Ic[j].denominator) // Ic[j].numerator, otypes=[object])(I)  # I/I_c, 2^P
        S = np.vectorize(lambda v: math.isqrt(v << P), otypes=[object])(y)                          # sqrt, 2^P
        Q = np.vectorize(lambda v: (1 << (2 * P)) // v, otypes=[object])(S)                         # 1/sqrt
        for G, out in ((S, Ws), (Q, Qs)):
            R, Im = hpfft.fft2(G.copy(), np.zeros_like(G), -1)
            R = np.vectorize(lambda v: v // (N * N), otypes=[object])(R)
            Im = np.vectorize(lambda v: v // (N * N), otypes=[object])(Im)
            Amp = np.maximum(amp(R), amp(Im)) * w
            keep = Amp >= 10.0 ** (-digits) * Amp.max()
            out.append(sorted(((int(T.k1[a, b]), int(T.k2[a, b])), (mant(R[a, b]), mant(Im[a, b])))
                              for a, b in zip(*np.nonzero(keep))))
        st["x%d_range" % (j + 1)] = [min(float(F(int(v), 1 << P)) - 1 for v in y.ravel()),
                                     max(float(F(int(v), 1 << P)) - 1 for v in y.ravel())]
    st.update(W_terms=[len(p) for p in Ws], Q_terms=[len(p) for p in Qs])
    return Ws, Qs, st
