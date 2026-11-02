#!/usr/bin/env python3
"""MAG-PACKED-GATE step 0: the packed box and window sizes of the MAG certificate at P = 128.

Reads the MAG package (`certificates/magnetic/` at `origin/mag-pilot` `0098a031`, copied by the caller to DATA) and
prints, for thresholds on the weighted size `|c_k| e^{2 pi rho |k|_1}` of the embedding's coefficients:
- the l-infinity box (half-widths) holding every coefficient above the threshold, in the certificate's keys (k, l)
  and in the resonance basis (a, b) = (2k + 3l, -k - 2l) (keys (2,-1), (3,-2) of the Hamiltonian's modes become
  (1,0), (0,1); the matrix is unimodular);
- the packed product window (4H + 1 per axis, the jet route's layout `Lw`) in slots, and in bits at slot widths
  400 (LG00's Full book `jbFull`) and 416, against the kernel's `Nat.pow` exponent limit 2^24;
- the landed checker's own product layouts and kept-output boxes per configuration (`mag_report.json`,
  `mag_advice.json`), which bound what the packed Full box must hold.

Usage: python3 -I scripts/packed/mag_feasibility.py DATA
"""
import json
import math
import os
import sys

CAP = 1 << 24


def main(data):
    c = json.load(open(os.path.join(data, "mag_cert.json")))
    rho = 3 / 1000
    S = [("u", c["emb"]["angle"][0]["half"]), ("p", c["emb"]["action"][0]["half"]),
         ("J", c["emb"]["action"][1]["half"])]
    print("embedding: %s" % ", ".join("%s %d half-keys" % (n, len(s)) for n, s in S))
    print("%-7s %6s | %-16s %8s %7s %7s | %-14s %7s %6s" % ("thresh", "keys", "box (k,l)", "window", "Mbit400",
                                                            "Mbit416", "box (a,b)", "window", "Mbit"))
    for thr in [1e-8, 1e-10, 1e-12, 1e-15, 1e-18, 1e-20, 1e-22, 1e-24, 1e-26]:
        bk = bl = ba = bb = n = 0
        for _, s in S:
            for (k, l), (re, im) in s:
                v = math.hypot(int(re), int(im)) / 2 ** 128
                if v * math.exp(2 * math.pi * rho * (abs(k) + abs(l))) > thr:
                    n += 1
                    bk, bl = max(bk, abs(k)), max(bl, abs(l))
                    ba, bb = max(ba, abs(2 * k + 3 * l)), max(bb, abs(k + 2 * l))
        wo, wr = (4 * bk + 1) * (4 * bl + 1), (4 * ba + 1) * (4 * bb + 1)
        print("%-7.0e %6d | %-16s %8d %7.1f %7.1f | %-14s %7d %6.1f" % (
            thr, n, "%d x %d" % (bk, bl), wo, wo * 400 / 1e6, wo * 416 / 1e6, "%d x %d" % (ba, bb), wr,
            wr * 400 / 1e6))
    print("Nat.pow exponent limit: %d bits = %.2f Mbit" % (CAP, CAP / 1e6))
    print("largest window under the limit at w = 400: %d slots" % (CAP // 400))

    r = json.load(open(os.path.join(data, "mag_report.json")))
    a = json.load(open(os.path.join(data, "mag_advice.json")))
    P = r["products"]
    nf = len(a["cfgFull"])
    for name, prods, book in (("cfgFull", P[:nf], a["cfgFull"]), ("cfgLow", P[nf:], a["cfgLow"])):
        assert [json.dumps(p["key"]) for p in prods] == [json.dumps(e[0]) for e in book]
        hk = max(max(-p["target"][0][0], p["target"][0][0] + p["target"][1][0] - 1) for p in prods)
        hl = max(max(-p["target"][0][1], p["target"][0][1] + p["target"][1][1] - 1) for p in prods)
        la = [e[1][2]["la"] for e in book]
        ik = max(-x[0][0] for x in la)
        il = max(-x[0][1] for x in la)
        one = sum(1 for x in la if x[1] == [1, 1])
        print("%s: %d products (%d with a one-slot factor); largest input layout +-%d x +-%d; kept outputs up to "
              "|k| <= %d, |l| <= %d; landed slot widths %d..%d; remainder sum %.2e" % (
                  name, len(prods), one, ik, il, hk, hl, min(p["w"] for p in prods), max(p["w"] for p in prods),
                  sum(p["rem"] for p in prods)))
    inv = r["check"]["checkInvariance"]["info"]
    print("invariance: rows %s, err %.3g, margin %.3g (%.2f %% of err)" % (
        ["%.3g" % x for x in inv["rows"]], inv["err"], inv["margin"], 100 * inv["margin"] / inv["err"]))
    en = r["check"]["checkEnergy"]["info"]
    print("energy: value %.3g, err %.3g" % (en["value"], en["err"]))


if __name__ == "__main__":
    main(sys.argv[1])
