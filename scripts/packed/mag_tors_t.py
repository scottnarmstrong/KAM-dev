#!/usr/bin/env python3
"""MAG option 2: the mirrors of `mag_tors.py` on truncated boundary memos (untrusted tooling).

The core's truncated route (`KAM/CertificateSharp/Packed/Trunc/`) checks the `DK` memo of the Gram,
torsion and frame stages and the `D²K` memo of the torsion against the landed models truncated to a
small box (`jBoxTrunc`: the terms without a slot on the box dropped into the radius at `supNormUp`),
and takes as inverse witness the certificate's `gramInv` truncated to the same box (`gramInvTrunc`).
The invariance keeps the exact full-box `DK` memo. This computes the same truncated memos and runs
the Gram core, the rounded torsion, the frames and the invariance and energy tests with them
(`mag_tors.py`'s functions, unchanged), on a Low chain at the small box.

Writes OUT/tors.pkl (as `mag_tors.py`, plus the truncated and the full memos) and prints the verdicts.
Usage:
  python3 -I scripts/packed/mag_tors_t.py DATA LOW_CHAIN.json LOW_MIRROR.pkl FULL_CHAIN.json \
      FULL_MIRROR.pkl OUT --box=HK,HL [--witness=mag_witness_packed.json]
"""
import json
import os
import pickle
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mag_tors as MT          # noqa: E402

GC, SP, M, T, C, R = MT.GC, MT.SP, MT.M, MT.T, MT.C, MT.R
P, Q, n = MT.P, MT.Q, MT.n


def trunc_entry(B, Wm, m, inbox):
    """`jBoxTrunc W L m` (JetLeaf.lean) at degree 0, then the memo entry (mantissas, radius / 2^P)."""
    assert m.deg == 0
    kept = [t for t in m.poly if inbox(t[0])]
    drop = [t for t in m.poly if not inbox(t[0])]
    rad = B.upAdd(m.rad, M.supNormUp(B, Wm, drop))
    mt = SP.toMants(B, P, kept)
    assert mt is not None
    return mt[0], mt[1], F(rad, 2 ** P), len(drop)


def load_mag_t(data, hk, hl):
    """`mag_tors.load_mag` with the truncated memos and inverse witness; the full memo kept for the
    invariance."""
    D = MT.load_mag(data)
    B, Wm, K, pe = D["B"], D["Wm"], D["K"], D["pe"]
    inbox = lambda k: len(k) == 2 and abs(k[0]) <= hk and abs(k[1]) <= hl
    gmT, drops = {}, 0
    for r in range(2 * n):
        for a in range(n):
            m = (C.dkAngleModel(B, n, K, Wm, pe, r, a) if r < n
                 else C.dkActionModel(B, n, K, Wm, pe, r - n, a))
            re_, im_, rad, nd = trunc_entry(B, Wm, m, inbox)
            gmT[(r, a)] = (re_, im_, rad)
            drops += nd
    d2T = []
    for r in range(2 * n):
        for j in range(n):
            for l in range(n):
                re_, im_, rad, nd = trunc_entry(B, Wm, C.d2kModel(B, n, K, Wm, pe, r, j, l), inbox)
                d2T.append((re_, im_, rad))
    BT = [[[t for t in D["Bpolys"][i][j] if inbox(t[0])] for j in range(n)] for i in range(n)]
    db = T.gram_core(B, n, P, Q, D["w"], gmT, BT, D["sigB_mu"])
    assert db is not None, "the packed Gram core on the truncated memo fails"
    eps = C.gramInvRadius(B, db)
    assert eps is not None
    mx = lambda es: max([1] + [abs(v) for e_ in es for _, v in e_[0] + e_[1]])
    p2 = lambda x: 2 ** x.bit_length()
    DT = dict(D, gm=gmT, d2=d2T, Bpolys=BT, db=db, eps=eps, bD=p2(mx(d2T)),
              bK=2 ** max(mx(gmT.values()).bit_length(), 1),
              L1=((-hk, -hl), (2 * hk + 1, 2 * hl + 1)), gmF=D["gm"], dbF=D["db"], epsF=D["eps"],
              box_t=(hk, hl), dropped=drops)
    return DT


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    opts = dict(a[2:].split("=", 1) for a in sys.argv[1:] if a.startswith("--"))
    data, lowj, lowc, fullj, fullc, out = args[:6]
    hk, hl = (int(x) for x in opts["box"].split(","))
    low, full = json.load(open(lowj)), json.load(open(fullj))
    assert tuple(low["box"]) == (hk, hl), ("the Low chain is not on the truncation box", low["box"])
    D = load_mag_t(data, hk, hl)
    val = lambda x: float(F(x, 2 ** P))
    print("gram core, full memo (mirror):", [val(x) for x in D["dbF"]], "eps", val(D["epsF"]))
    print("gram core, truncated memo (mirror):", [val(x) for x in D["db"]], "eps", val(D["eps"]),
          "box", (hk, hl), "dropped DK terms", D["dropped"])
    print("DK radii (truncated):", {k: float(v[2]) for k, v in D["gm"].items()})
    S = MT.compute_j(D, low, lowc)
    wpath = opts.get("witness", os.path.join(os.path.dirname(os.path.abspath(data)), "witness",
                                             "mag_witness_packed.json"))
    wp = json.load(open(wpath))
    fr = MT.frames(S, wp[0]["witness"]["R"])
    print("frames (mirror):", fr["ok"], {k: float(v) for k, v in fr["edges"].items()},
          {k: float(v) for k, v in fr["claims"].items()})
    SF = dict(S, D=dict(D, gm=D["gmF"]))
    SF["K"] = R.inputs(S["ctx"], dict(D, gm=D["gmF"], Bpolys=MT.load_mag(data)["Bpolys"],
                                      eps=D["epsF"]), P)[0]
    ie = MT.inv_energy(SF, full, fullc)
    print("invariance (mirror, full memo):", json.dumps(ie))
    os.makedirs(out, exist_ok=True)
    pickle.dump(dict(S={k: v for k, v in S.items() if k != "ctx"}, frames=fr, inv_energy=ie),
                open(os.path.join(out, "tors.pkl"), "wb"), protocol=pickle.HIGHEST_PROTOCOL)


if __name__ == "__main__":
    main()
