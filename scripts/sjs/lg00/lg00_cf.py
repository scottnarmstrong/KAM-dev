#!/usr/bin/env python3
"""LG00-PREP P2 data: the exact continued fractions of LG00's frequency ratios (curves Gamma', Gamma'' of eq. (51)).

Untrusted tooling; the Lean file KAM/Planetary/LG00/Frequency.lean checks every number it uses.
With g = (sqrt 5 - 1)/2 and phi = (1 + sqrt 5)/2 = 1/g:
    r = (a + b g)/(c + d g) = (A + B sqrt 5)/D        (exact, A, B, D integers, D > 0, gcd 1)
Complete quotients xi_0 = r, xi_{j+1} = 1/(xi_j - a_j), a_j = floor(xi_j), each written xi_j = (P_j + Q_j sqrt 5)/R_j
(R_j > 0, gcd(P_j, Q_j, R_j) = 1), until xi_N = phi = (1 + sqrt 5)/2 (then every later quotient is phi: the
expansion of r is [a_0; a_1, ..., a_{N-1}, 1, 1, ...]).  Also: the minimal polynomial of r, the prefix Moebius matrix
(r = (P1 phi + P0)/(Q1 phi + Q0)), the explicit convergents p_n/q_n for n < N + 8 and the products
(q_n + |p_n|) |q_n r - p_n| (mpmath), and the infimum over them.
Usage: python3 -I lg00_cf.py [--json OUT]
"""
import sys, json, math
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 120
CURVES = {"Gamma1": (5797287, 2625484, 10316626, 4672209), "Gamma2": (2899483, 818219, 5137345, 1449732)}
S5 = mp.sqrt(5)


def exact_r(a, b, c, d):
    """r = (a + b g)/(c + d g), g = (sqrt5 - 1)/2  ->  (A + B sqrt5)/D."""
    # numerator (2a - b + b s)/2, denominator (2c - d + d s)/2
    n0, n1, d0, d1 = 2 * a - b, b, 2 * c - d, d
    # (n0 + n1 s)(d0 - d1 s) / (d0^2 - 5 d1^2)
    A = n0 * d0 - 5 * n1 * d1
    B = n1 * d0 - n0 * d1
    D = d0 * d0 - 5 * d1 * d1
    if D < 0:
        A, B, D = -A, -B, -D
    g = math.gcd(math.gcd(A, B), D)
    return A // g, B // g, D // g


def val(P, Q, R):
    return (P + Q * S5) / R


def floor_exact(P, Q, R):
    """floor of (P + Q sqrt5)/R, R > 0, by integer square roots (no floating point)."""
    # x = (P + Q s)/R ; floor x = largest a with a R <= P + Q s  <=> a R - P <= Q s
    x = val(P, Q, R)
    a = int(mp.floor(x))
    for cand in (a - 1, a, a + 1):
        lhs = cand * R - P                       # need lhs <= Q s
        ok = (lhs <= 0 and Q >= 0) or (Q >= 0 and lhs * lhs <= 5 * Q * Q) if Q >= 0 else (lhs < 0 and lhs * lhs >= 5 * Q * Q)
        lhs2 = (cand + 1) * R - P                # need lhs2 > Q s
        ok2 = (lhs2 > 0 and Q <= 0) or (lhs2 > 0 and lhs2 * lhs2 > 5 * Q * Q) if Q >= 0 or lhs2 > 0 else False
        if Q < 0:
            ok2 = lhs2 >= 0 or lhs2 * lhs2 < 5 * Q * Q
        if ok and ok2:
            return cand
    raise ValueError("floor")


def step(P, Q, R, a):
    """1/((P + Q s)/R - a) = R/((P - aR) + Q s) = R((P - aR) - Q s)/((P - aR)^2 - 5 Q^2)."""
    u = P - a * R
    P2, Q2, R2 = R * u, -R * Q, u * u - 5 * Q * Q
    if R2 < 0:
        P2, Q2, R2 = -P2, -Q2, -R2
    g = math.gcd(math.gcd(P2, Q2), R2)
    return P2 // g, Q2 // g, R2 // g


def expand(a, b, c, d, extra=8):
    A, B, D = exact_r(a, b, c, d)
    P, Q, R = A, B, D
    quots, cq = [], []
    for j in range(80):
        cq.append((P, Q, R))
        if (P, Q, R) == (1, 1, 2):
            break
        aj = floor_exact(P, Q, R)
        quots.append(aj)
        P, Q, R = step(P, Q, R, aj)
    N = len(quots)
    assert cq[-1] == (1, 1, 2), "no golden tail"
    full = quots + [1] * extra
    # convergents p_n/q_n
    p, q = [], []
    pm2, pm1, qm2, qm1 = 0, 1, 1, 0
    for an in full:
        pn, qn = an * pm1 + pm2, an * qm1 + qm2
        p.append(pn); q.append(qn)
        pm2, pm1, qm2, qm1 = pm1, pn, qm1, qn
    r = val(A, B, D)
    prods = [float((qn + abs(pn)) * abs(qn * r - pn)) for pn, qn in zip(p, q)]
    # prefix Moebius matrix: r = (p_{N-1} phi + p_{N-2})/(q_{N-1} phi + q_{N-2})
    P1, P0, Q1, Q0 = p[N - 1], p[N - 2], q[N - 1], q[N - 2]
    phi = (1 + S5) / 2
    assert abs((P1 * phi + P0) / (Q1 * phi + Q0) - r) < mp.mpf(10) ** -100
    # minimal polynomial: D^2 x^2 - 2 A D x + (A^2 - 5 B^2) (divided by the gcd)
    mA, mB, mC = D * D, -2 * A * D, A * A - 5 * B * B
    gm = math.gcd(math.gcd(mA, mB), mC)
    return dict(abcd=[a, b, c, d], A=A, B=B, D=D, r=mp.nstr(r, 40), conj=mp.nstr(val(A, -B, D), 40),
                minpoly=[mA // gm, mB // gm, mC // gm], N=N, quotients=quots, complete=[list(t) for t in cq],
                moebius=dict(P1=P1, P0=P0, Q1=Q1, Q0=Q0, det=P1 * Q0 - P0 * Q1),
                convergents=[[pn, qn] for pn, qn in zip(p, q)], products=prods,
                inf_product=min(prods), argmin=int(min(range(len(prods)), key=lambda i: prods[i])))


def main():
    out = {}
    for name, abcd in CURVES.items():
        e = expand(*abcd)
        out[name] = e
        print("%s: r = (%d + %d sqrt5)/%d = %s" % (name, e["A"], e["B"], e["D"], e["r"]))
        print("  minimal polynomial %s, conjugate %s" % (e["minpoly"], e["conj"]))
        print("  N = %d quotients %s, then 1s; Moebius %s" % (e["N"], e["quotients"], e["moebius"]))
        print("  max |P|, |Q|, R of the complete quotients: %d, %d, %d" % (
            max(abs(t[0]) for t in e["complete"]), max(abs(t[1]) for t in e["complete"]),
            max(t[2] for t in e["complete"])))
        print("  inf over convergents n < N + 8: %.12f at n = %d (q = %d)" % (
            e["inf_product"], e["argmin"], e["convergents"][e["argmin"]][1]))
    if "--json" in sys.argv:
        json.dump(out, open(sys.argv[sys.argv.index("--json") + 1], "w"), indent=1)


if __name__ == "__main__":
    main()
