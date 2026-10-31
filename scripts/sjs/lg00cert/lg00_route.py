#!/usr/bin/env python3
"""LG00-CERT: the v2 route thresholds of the LG00 certificate (untrusted tooling).

Reuses SO's exact route-A mirror (scripts/spin_orbit/v2_q.py, v2_r2.py: okB, caps, X*, refinedCore; read-only) with
the LG00 parameters of a dry run (lg00_gen.py report) and the LG00 frequency box.  Branches:
  sharp    the landed sharpTest (lg00_sharp.py);
  frozen   routeAFrozen: classical constants, default initial values;
  refined  routeARefined with classical sites (no frequency-specific small-divisor certification), the refined claim R
           (Ham sums of the disc pass, frame majorants) as given.
Usage: python3 -I lg00_route.py REPORT.json [R.json]
"""
import sys, os, json, math
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "scripts", "spin_orbit"))
sys.path.insert(1, os.path.join(ROOT, "scripts", "apost_sharp"))
sys.path.insert(0, os.path.join(ROOT, "scripts", "sjs", "lg00"))
import v2_q as V            # noqa: E402
import v2_r2 as D           # noqa: E402
import lg00_sharp as SH     # noqa: E402

n = 2


def params_of(report):
    p = {k: F(v) for k, v in report["params"].items()}
    p["kappa"] = F(160000)
    p["tau"] = int(p["tau"])          # an int, as v2_r2.package (the float pass keeps it exact)
    return p


def box_of(report):
    """the generator's box: omega* = (kappa/s) omega_2 (r, 1); only boxNormUp / freqNormLo enter the route tests"""
    sys.path.insert(0, os.path.join(ROOT, "scripts", "sjs", "lg00"))
    import lg00_gen as G
    return [(F(c), F(r)) for c, r in G.freq_box(F(160000) / F(report["params"]["s"]))]


def classical_sites(p, kp, J):
    d0 = min(F(1), (p["rho"] - p["rhoInf"]) / 6)
    out = {}
    for s in range(kp):
        d = F(1, 2) ** s * d0
        r = min(p["rho"] - 6 * d0 * (1 - F(1, 2) ** s), F(1))
        out[("d", s)] = V.classical_c(n, 1, J, d)
        out[("b", s)] = V.classical_c(n, 1, J, r)
    return out


def evaluate(p, box, R=None, kp_frozen=5, kp_ref=3, th=F(1, 8), J=20):
    out = {}
    ok, si = SH.sharp_test(dict(p, err=F(1, 10 ** 40), disp=F(10) ** 10))
    out["sharp"] = dict(log10_thr=math.log10(float(si["threshold"])))
    d0 = min(F(1), (p["rho"] - p["rhoInf"]) / 6)
    scale = p["gamma"] ** 4 * d0 ** 4
    for branch, kp in (("frozen", kp_frozen), ("refined", kp_ref)):
        if branch == "refined" and R is None:
            continue
        sites = classical_sites(p, kp, J) if branch == "refined" else None
        Xs = D.max_Xs(branch, p, box, kp, th, J, R, sites)
        out[branch] = dict(kp=kp, Xs=str(Xs), log10_thr=math.log10(float(Xs * scale)))
    return out


if __name__ == "__main__":
    rep = json.load(open(sys.argv[1]))
    R = {k: F(v) for k, v in json.load(open(sys.argv[2])).items()} if len(sys.argv) > 2 else None
    p, box = params_of(rep), box_of(rep)
    print("box", [(float(a), float(b)) for a, b in box])
    print(json.dumps(evaluate(p, box, R), indent=1))
