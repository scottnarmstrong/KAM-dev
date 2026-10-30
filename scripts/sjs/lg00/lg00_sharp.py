#!/usr/bin/env python3
"""LG00-PREP: exact mirror of the sharp certifier's threshold test `KAM.CertificateSharp.sharpTest`.

Untrusted tooling; transcribes KAM/CertificateSharp/ConstantsQ.lean (the Q-mirrors at kappa = tau) and
KAM/CertificateSharp/Constants.lean (`sqrtUpQ`, `cRRadQ`, `cRRQ`) literally, in exact Fractions:
    sharpTest c := sharpIsoC1Q * err < gamma^4 rho^(4 tau)
                && max (sharpIsoC2Q, sharpIsoC3Q) * err <= disp * (gamma^2 rho^(2 tau))
with c_R := cRRQ n tau.  `sharp_test(params, n)` returns (ok, info) with the two ratios and the constants.
"""
import math
from fractions import Fraction as F

PI6 = F(3141592, 1000000)


def sqrtUpQ(x):
    """(x / s + s) / 2 with s = (Nat.sqrt ceil(x * 10^6) + 1) / 1000."""
    x = F(x)
    c = -((-x * 10 ** 6).numerator // (x * 10 ** 6).denominator) if x * 10 ** 6 != int(x * 10 ** 6) else int(x * 10 ** 6)
    c = math.ceil(x * 10 ** 6) if True else c
    s = F(math.isqrt(max(c, 0)) + 1, 1000)
    return (x / s + s) / 2


def cRRadQ(n, tau):
    return F(2) ** n * (6 * (1 + F(2) ** tau) * (2 * F(tau) / (F(2718, 1000) * PI6)) ** (2 * tau))


def cRRQ(n, tau):
    return (2 * PI6) ** -1 * sqrtUpQ(cRRadQ(n, tau))


def consts(n, tau, cR, M, sK, sB, sT, gb, mu, nu):
    n = F(n)
    thetaS = 2 * n * sK * sB * (M + 1)
    cOm = 2 * n * (n + 1) * cR * sK
    cSym = max(F(1), sB ** 2) * cOm
    cRed = 2 * n * sK * max(n * sB, n + sB)
    cT0 = 4 * n * M * sK ** 2 * sB ** 2
    cT1 = 2 * n ** 2 * sK * sB ** 2
    wT = 4 * n * M * sK ** 2 + 2 * n * (n + 1) * sK
    cT2 = F(2) ** (tau + 1) * sB ** 3 * wT * cOm
    hT = cT0 + 1
    cGram = 2 * n * sK * (n * (1 + F(1, 8)) + 1)
    cB = F(8, 7) * sB ** 2 * cGram
    cDab = 4 * F(8, 7) ** 4 * n * M * sK ** 2 * sB ** 2 * (2 * cB / sB + (n + 1) / sK + 1)
    cDc = 2 * n * F(8, 7) ** 5 * sK * sB ** 3 * wT * (n + F(8, 7))
    iCS = sT * max(2 * n * sK * sB * gb + 2 * n * cR * sK * hT, gb + 2 * n * cR * M * sK ** 2 * sB)
    iCXiN = iCS + 2 * n * cR * sK
    iCG = hT * iCXiN + thetaS * iCS + 2 * n * sK * sB * gb
    iCDXi = max(iCG, 2 * n * sK * gb)
    iCXi = max(cR * iCG, gb * iCXiN)
    iCDK = sK * (cR * iCG + sB * gb * iCXiN)
    iCDw = thetaS * gb * iCS
    iCP = (M * sK + n) * (1 + sB) + 2 * n * sK ** 2 * sB ** 2 * (2 * M * sK + n + 1)
    iCdK = iCP * iCXi + sK * (1 + sB) * gb * iCDXi
    iCLin = cRed * iCXi + cSym * iCDXi + thetaS * cOm * iCS
    iCE1 = 2 * sK * (1 + sB) * gb ** 2 * iCLin + M / 2 * iCDK ** 2 + gb * iCS * iCdK
    iCE2 = gb * n * (2 * n * sK * gb + thetaS * cOm) * cR * iCG + M / 2 * iCDK ** 2
    iCE = max(iCE1, iCE2)
    iCDT = ((cDab + cDc) * iCDK + (1 + F(8, 7) ** 3) * cT1 * gb ** 2
            + (1 + F(8, 7) ** 5) * sB ** 3 * wT * cOm * gb)
    iCDTb = max(iCDT + iCDw, n * iCDw + 2 * n ** 2 * (1 + F(8, 7) ** 2) * sK * sB * gb ** 2)
    iRateD = n * iCDK
    iRateB = cB * iCDK
    iRateT = F(8, 7) * sT ** 2 * iCDTb
    iCStep = max(gb ** 4 * (1 + cT1) + gb ** 3 * cT2,
                 max(2 * gb ** 3 * cSym,
                     max(gb ** 2 * iRateD / (F(1, 8) * sK),
                         max(gb ** 2 * sB * cGram * iCDK / F(1, 8),
                             max(gb ** 2 * sT * iCDTb / F(1, 8), iCE)))))
    iCSum = 4 * gb ** 2 * max(2 * iCDK, max(iRateD, max(iRateB, iRateT)))
    iCStar = max(F(2) ** (2 * (2 * tau)) * iCE,
                 max(iCStep, max(iCSum / mu, 4 * gb ** 2 * iCDw / nu)))
    return dict(iCStar=iCStar, iCDK=iCDK, iCDw=iCDw, iCE=iCE, iCStep=iCStep, iCSum=iCSum)


def delta0sQ(rho, rhoinf):
    return min(F(1), (rho - rhoinf) / 6)


def sharp_consts(n, tau, p):
    cR = cRRQ(n, tau)
    k = consts(n, tau, cR, p["M"], p["sK"], p["sB"], p["sT"], p["gbar"], p["mu"], p["nu"])
    d0 = delta0sQ(p["rho"], p["rhoInf"])
    C1 = p["rho"] ** (4 * tau) * max(p["gbar"] ** 4, k["iCStar"] / d0 ** (2 * (2 * tau)))
    C2 = 2 * k["iCDK"] * p["rho"] ** (2 * tau) / d0 ** (2 * tau)
    C3 = 2 * k["iCDw"] * p["rho"] ** (2 * tau) / d0 ** (2 * tau)
    return dict(cR=cR, C1=C1, C2=C2, C3=C3, delta0=d0, **k)


def sharp_test(p, n=2):
    tau = int(p["tau"])
    k = sharp_consts(n, tau, p)
    lhs1, rhs1 = k["C1"] * p["err"], p["gamma"] ** 4 * p["rho"] ** (4 * tau)
    lhs2, rhs2 = max(k["C2"], k["C3"]) * p["err"], p["disp"] * (p["gamma"] ** 2 * p["rho"] ** (2 * tau))
    ok = lhs1 < rhs1 and lhs2 <= rhs2
    info = dict(C1_ratio=lhs1 / rhs1, C2_ratio=(lhs2 / rhs2) if rhs2 else None, C1=k["C1"], C2=k["C2"], C3=k["C3"],
                cR=k["cR"], threshold=rhs1 / k["C1"])
    return ok, info


def min_disp(p, n=2):
    tau = int(p["tau"])
    k = sharp_consts(n, tau, p)
    return max(k["C2"], k["C3"]) * p["err"] / (p["gamma"] ** 2 * p["rho"] ** (2 * tau))


if __name__ == "__main__":
    print("cRRQ(2, 1) =", float(cRRQ(2, 1)), cRRQ(2, 1))
