#!/usr/bin/env python3
"""LG00-PREP P1, part 1: the exact chart and the HamExpr of h~ (sqrt node) or of its Taylor model h_K.

Untrusted tooling; every number of the emitted certificate is exact (Fractions).
1. Normal modes with a RATIONAL matrix Q (the double-precision normal-mode matrix of lg00_model rounded at 10^-24):
   eta = Q Y, xi = Q^{-T} X is exactly symplectic for any invertible Q, so H'(X, Y) = H(Q^{-T} X, Q Y) is a polynomial
   with exact rational coefficients (its quadratic part is diagonal up to the rounding of Q).
2. Action-angle variables (LG00's (14)) X_j = sqrt(2 I_j) cos phi_j, Y_j = sqrt(2 I_j) sin phi_j turn each monomial
   into rational multiples of (2I_1)^{m_1/2} (2I_2)^{m_2/2} cos(k.phi) (sines cancel: H' is even in Y).  The table
   `aa_table` holds the exact C_{m,k}, k in a half-plane (cos(k.phi) carries the +-k pair).
3. The certificate's chart: phi = 2 pi theta (period-1 angles), I = I_c + ell a with I_c = (s_1^2, s_2^2) rational
   squares, time scale c = 2 pi kappa, so  h~(theta, a) = (kappa / ell) h(2 pi theta, I_c + ell a)  has the time-c flow
   of h and the frequency omega~ = kappa omega (no pi anywhere).
4. The factor sqrt(2 I_1) sqrt(2 I_2) of the odd-m terms has two forms (`Chart(form=...)`):
   * form "sqrt" (default): the landed `HamExpr.sqrt` node (KAM/Certificate/Expr/Sqrt.lean, D45); since
     2 I_j = 2 s_j^2 (1 + x_j), x_j = ell a_j / s_j^2, the certified Hamiltonian is h~ itself,
         h~ = (kappa/ell) [ A(theta, a) + 2 s_1 s_2 sqrt(1 + x_1) sqrt(1 + x_2) B(theta, a) ]
     (sqrtE is the principal root; the ball pass certifies Re(1 + x_j) > 0 on the domain).  Two roots of the linear
     factors, not one root of their product: the ball pass's derivative bounds are tighter (largest 5157 against
     6115 on the dry run's domain; the Taylor form gives 4791);
   * form "taylor": 2 s_1 s_2 sqrt(1 + x_1) sqrt(1 + x_2), x_j = ell a_j / s_j^2, is replaced by
     2 s_1 s_2 T_K(x_1) T_K(x_2), T_K the degree-K Taylor polynomial of sqrt(1 + x); the certified Hamiltonian is
         h_K = (kappa/ell) [ A(theta, a) + 2 s_1 s_2 T_K(x_1) T_K(x_2) B(theta, a) ]
     and `remainder_bound` bounds |h~ - h_K| on a domain |Im theta_j| <= rho_H, |a_j - c_j| <= r_j.
   A (even m) and B (odd m, the factor sqrt(4 I_1 I_2) removed) are trigonometric polynomials with polynomial
   coefficients.
"""
import os, sys, math
import numpy as np
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lg00_data as D        # noqa: E402
import lg00_model as MM      # noqa: E402

KM = 6


def rational_Q(digits=24):
    Q, lam = MM.normal_modes()
    return [[F(float(Q[i, j])).limit_denominator(10 ** digits) for j in range(2)] for i in range(2)]


def inv2(M):
    a, b = M[0]; c, d = M[1]
    det = a * d - b * c
    return [[d / det, -b / det], [-c / det, a / det]]


def poly_mul(p, q):
    r = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            r[e] = r.get(e, 0) + c1 * c2
    return {e: c for e, c in r.items() if c != 0}


def H_prime(Q):
    """H'(X1, X2, Y1, Y2) exact: xi = Q^{-T} X, eta = Q Y."""
    Qi = inv2(Q)
    Qit = [[Qi[0][0], Qi[1][0]], [Qi[0][1], Qi[1][1]]]
    lin = [{(1, 0, 0, 0): Qit[i][0], (0, 1, 0, 0): Qit[i][1]} for i in range(2)] + \
          [{(0, 0, 1, 0): Q[i][0], (0, 0, 0, 1): Q[i][1]} for i in range(2)]
    out = {}
    for c, e in D.coeffs():
        p = {(0, 0, 0, 0): c}
        for i in range(4):
            for _ in range(e[i]):
                p = poly_mul(p, lin[i])
        for k, v in p.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}


def trig_exact(a, b):
    """cos^a x sin^b x = sum_k t_k e^{ikx}, t_k = (re, im) Fractions, as a dict k -> (re, im)."""
    t = {0: (F(1), F(0))}
    cs = {1: (F(1, 2), F(0)), -1: (F(1, 2), F(0))}
    sn = {1: (F(0), F(-1, 2)), -1: (F(0), F(1, 2))}
    for f, n in ((cs, a), (sn, b)):
        for _ in range(n):
            r = {}
            for k1, (x1, y1) in t.items():
                for k2, (x2, y2) in f.items():
                    k = k1 + k2
                    re, im = r.get(k, (F(0), F(0)))
                    r[k] = (re + x1 * x2 - y1 * y2, im + x1 * y2 + y1 * x2)
            t = r
    return t


def aa_table(Hp):
    """{(m1, m2, k1, k2): C} exact, for k in the half-plane (k1 > 0 or k1 == 0 and k2 >= 0); the term is
    C (2I1)^{m1/2} (2I2)^{m2/2} cos(k1 phi1 + k2 phi2).  Checks that the sine parts vanish."""
    full = {}
    for (a1, a2, b1, b2), c in Hp.items():
        t1, t2 = trig_exact(a1, b1), trig_exact(a2, b2)
        m = (a1 + b1, a2 + b2)
        for k1, (x1, y1) in t1.items():
            for k2, (x2, y2) in t2.items():
                re, im = x1 * x2 - y1 * y2, x1 * y2 + y1 * x2
                key = m + (k1, k2)
                pr, pi_ = full.get(key, (F(0), F(0)))
                full[key] = (pr + c * re, pi_ + c * im)
    out = {}
    for (m1, m2, k1, k2), (re, im) in full.items():
        if (k1, k2) < (0, 0):
            continue
        if (k1, k2) == (0, 0):
            assert im == 0
            if re != 0:
                out[(m1, m2, 0, 0)] = re
            continue
        re2, im2 = full.get((m1, m2, -k1, -k2), (F(0), F(0)))
        assert re2 == re and im2 == -im, "not real"
        assert im == 0, "sine part"
        if re != 0:
            out[(m1, m2, k1, k2)] = 2 * re              # c e^{ik} + c e^{-ik} = 2c cos
    return out


def binom_half(K):
    b = [F(1)]
    for i in range(1, K + 1):
        b.append(b[-1] * (F(1, 2) - (i - 1)) / i)
    return b


def taylor_expr(x_expr, K):
    b = binom_half(K)
    e = ("const", b[K])
    for i in range(K - 1, -1, -1):
        e = ("add", ("const", b[i]), ("mul", x_expr, e))
    return e


class Chart:
    """kappa, ell, s = (s1, s2) (I_c = s^2); form "sqrt" (exact h~) or "taylor" (h_K, degree K)."""

    def __init__(self, kappa, ell, s, K=19, qdigits=24, form="sqrt"):
        assert form in ("sqrt", "taylor")
        self.kappa, self.ell, self.s, self.K = F(kappa), F(ell), [F(x) for x in s], K
        self.form = form
        self.Ic = [x * x for x in self.s]
        self.Q = rational_Q(qdigits)
        self.Hp = H_prime(self.Q)
        self.table = aa_table(self.Hp)

    def hamexpr(self):
        """HamExpr tuple (scripts/spin_orbit/adv_jet.py format, plus ("sqrt", e)) of h~ or h_K in (theta, a)."""
        kap, ell = self.kappa, self.ell
        twoI = [("add", ("const", 2 * self.Ic[j]), ("mul", ("const", 2 * ell), ("action", j))) for j in range(2)]
        x = [("mul", ("const", ell / self.Ic[j]), ("action", j)) for j in range(2)]
        if self.form == "sqrt":
            # the operands 1 + x_j = I_j / I_c,j, in this slot order (lg00_gen keys the witnesses by it)
            r = [("sqrt", ("add", ("const", F(1)), x[j])) for j in range(2)]
            s12 = ("mul", ("const", 2 * self.s[0] * self.s[1]), ("mul", r[0], r[1]))
        else:
            s12 = ("mul", ("const", 2 * self.s[0] * self.s[1]),
                   ("mul", taylor_expr(x[0], self.K), taylor_expr(x[1], self.K)))
        groups = {}
        for (m1, m2, k1, k2), C in sorted(self.table.items()):
            groups.setdefault((m1, m2), []).append(((k1, k2), C))
        A, B = ("const", 0), ("const", 0)
        for (m1, m2), terms in sorted(groups.items()):
            trig = None
            for k, C in terms:
                t = ("const", C) if k == (0, 0) else ("mul", ("const", C), ("cosMode", k))
                trig = t if trig is None else ("add", trig, t)
            rad = None
            for j, m in enumerate((m1, m2)):
                e = m // 2
                if e >= 1:
                    p = twoI[j] if e == 1 else ("pow", twoI[j], e)
                    rad = p if rad is None else ("mul", rad, p)
            term = trig if rad is None else ("mul", rad, trig)
            if m1 % 2:
                B = ("add", B, term)
            else:
                A = ("add", A, term)
        return ("mul", ("const", kap / ell), ("add", A, ("mul", s12, B)))

    # ------------------------------------------------------------------ the remainder bound
    def remainder_bound(self, rhoH, centre, radius):
        """sup |h~ - h~_K| over |Im theta_j| <= rhoH, |a_j - centre_j| <= radius_j (complex), exact rationals except
        the cosh, bounded by exp: |cos(2 pi k.theta)| <= e^{2 pi rhoH |k|_1} <= (1 + 2 pi_up rhoH/64)^{64 |k|_1}
        with a crude rational upper bound.  Returns (bound, x_max, tail); the bound is 0 for the sqrt form."""
        Kt = self.K
        b = binom_half(Kt + 1)
        xmax = max((abs(F(centre[j])) + F(radius[j])) * self.ell / self.Ic[j] for j in range(2))
        assert xmax < 1
        # |sqrt(1+x) - T_K(x)| <= |b_{K+1}| x^{K+1}/(1 - x) for |x| <= xmax (|b_j| decreasing)
        tail = abs(b[Kt + 1]) * xmax ** (Kt + 1) / (1 - xmax)
        # |T_K(x)| <= sum |b_j| xmax^j,  |sqrt(1+x)| <= sqrt(1 + xmax) <= 1 + xmax/2
        Tmax = sum(abs(c) * xmax ** j for j, c in enumerate(b[:Kt + 1]))
        Smax = 1 + xmax / 2
        prod_err = Smax * tail + Tmax * tail
        # |B| majorant: sum |C| e^{2 pi rhoH |k|_1} |2I_1|^{(m1-1)/2} |2I_2|^{(m2-1)/2}
        ew = lambda kk: F(math.exp(2 * 3.1415927 * float(rhoH) * kk) * (1 + 1e-12)).limit_denominator(10 ** 12) + F(1, 10 ** 9)
        Imax = [self.Ic[j] + (abs(F(centre[j])) + F(radius[j])) * self.ell for j in range(2)]
        Bmax = F(0)
        for (m1, m2, k1, k2), C in self.table.items():
            if m1 % 2 == 0:
                continue
            r = abs(C) * ew(abs(k1) + abs(k2))
            for j, m in enumerate((m1, m2)):
                e = (m - 1) // 2
                r *= (2 * Imax[j]) ** e
            Bmax += r
        bound = abs(self.kappa / self.ell) * 2 * self.s[0] * self.s[1] * prod_err * Bmax
        if self.form == "sqrt":
            return F(0), xmax, F(0)
        return bound, xmax, tail


def default_chart(I0, kappa=F(160000), ell=F(3, 1000), K=19, form="sqrt"):
    """rational squares s_j^2 near the torus's mean actions I0 (s_j = rounded sqrt at 10^-7)."""
    s = [F(round(math.sqrt(float(x)) * 10 ** 7), 10 ** 7) for x in I0]
    return Chart(kappa, ell, s, K, form=form)


if __name__ == "__main__":
    d = np.load(os.path.join(HERE, "results", "lg00_torus_N128.npz"))
    ch = default_chart(d["I0"])
    print("Q (rational, 1e-24):", [[float(x) for x in r] for r in ch.Q])
    q2 = {e: float(c) for e, c in ch.Hp.items() if sum(e) == 2}
    print("H' quadratic part:", q2)
    print("H' monomials:", len(ch.Hp), " action-angle terms (half-plane):", len(ch.table))
    print("I_c = s^2:", [float(x) for x in ch.Ic], " (torus I0 %s)" % d["I0"])
    e = ch.hamexpr()
    import json
    print("HamExpr built; remainder bound at rhoH 0.02, radius 0.01:",
          [float(x) for x in ch.remainder_bound(F(2, 100), [0, 0], [F(1, 100), F(1, 100)])])
