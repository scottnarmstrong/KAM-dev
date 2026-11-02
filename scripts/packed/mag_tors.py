#!/usr/bin/env python3
"""MAG-PACKED-GATE: the bit-exact mirrors of the packed Gram core, the rounded torsion on the Low jet, the three
frame tests and the invariance and energy tests on the Full jet, for the MAG certificate (untrusted tooling).

`gen_cert.py` (`load`, `compute_j`, `frames`, `inv_energy`) reads an LG00-format Lean tree on a square box; this reads
the MAG package's JSON (`mag_cert.json`, `mag_witness.json`) with main's sofx mirror and runs the same arithmetic on
rectangular boxes (`torsr_gate_gen.Geo` and `r_book` with half-widths (HK, HL), rows of stride 4 HL + 1), products
through GMP (`gmpmul`). The jet nodes come from `mag_jet.py`'s mirror caches.
Writes OUT/tors.pkl (the torsion memos and book, the Gram data, the Full nodes' consumer values) and prints the
verdicts. Usage:
  python3 -I scripts/packed/mag_tors.py DATA LOW_CHAIN.json LOW_MIRROR.pkl FULL_CHAIN.json FULL_MIRROR.pkl OUT
"""
import json
import os
import pickle
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gmpmul                  # noqa: E402
import gen_cert as GC          # noqa: E402
T, R, G, A, C, M, SP, FR = GC.T, GC.R, GC.G, GC.A, GC.C, GC.M, GC.SP, GC.FR
import jet_gate_gen as JG      # noqa: E402
P, Q, n = GC.P, GC.Q, GC.n


class RGeo(R.Geo):
    """`torsr_gate_gen.Geo` on the rectangular box [-HK, HK] x [-HL, HL] (rows of stride s0)."""

    def __init__(self, hk, hl, s0):
        self.lo, self.dims = (-hk, -hl), (2 * hk + 1, 2 * hl + 1)
        self.wlo, self.wdims = (-2 * hk, -2 * hl), (4 * hk + 1, 4 * hl + 1)
        self.s0 = s0
        self.nb = (self.dims[0] - 1) * s0 + self.dims[1]

    def rmul(self, x, y):
        if not x or not y:
            return {}
        return R.unpack(gmpmul.mul(R.pack(x, self.lo, self.s0, self.nb), R.pack(y, self.lo, self.s0, self.nb)),
                        self.wlo, self.wdims, self.s0)


def rr_book(PP, q, w, hk, hl, b):
    """`torsr_gate_gen.r_book` on the rectangular box (the Lean formulas of `TorsR.lean`, unchanged)."""
    s0 = 4 * hl + 1
    Lb = ((-hk, -hl), (2 * hk + 1, 2 * hl + 1))
    Lw = ((-2 * hk, -2 * hl), (4 * hk + 1, 4 * hl + 1))
    Lu, LU0 = Lb, ((0, 0), (1, 1))
    Nb, Nu, N0 = R.dense(Lb, s0), R.dense(Lu, s0), 1
    ml = lambda Na, Nb_, x, y: 2 * min(Na, Nb_) * x * y
    nn = n
    bK, bB, bD, bA, bF, bR = b["bK"], b["bB"], b["bD"], b["bA"], b["bF"], b["bR"]
    ld = dict(aN=nn * ml(Nb, Nb, bK, bB), aDL=nn * ml(Nb, N0, bD, bF),
              aDG=2 * nn * ml(Nb, Nb, bR, bK) + 2 * nn * ml(Nb, Nb, bK, bR), aC=nn * ml(Nb, Nb, bB, bR),
              aDGi=nn * ml(Nb, Nb, bR, bB), aDN=nn * ml(Nb, Nb, bR, bB) + nn * ml(Nb, Nb, bK, bR),
              aXN=2 * nn * ml(Nb, Nb, bA, bR) + ml(Nb, Nu, bR, 2 ** PP), aT=2 * nn * ml(Nb, Nb, bR, bR),
              aY=2 * nn * ml(Nb, Nb, bA, bR))
    aW = max(ld[k] for k in ("aN", "aDG", "aC", "aDGi", "aDN", "aXN"))
    aL = ld["aDL"]
    resW = aW + ml(Nb, Nu, bR, 2 ** PP)
    resL = aL + ml(Nb, N0, bR, 2 ** PP)
    ls = dict(lK=bK.bit_length(), lB=bB.bit_length(), lD=bD.bit_length(), lA=bA.bit_length(),
              lR=bR.bit_length(), lW=resW.bit_length(), lL=resL.bit_length())
    guards = [(Lb, ls[k]) for k in ("lK", "lB", "lD", "lA", "lR")] + [(Lw, ls["lW"]), (Lb, ls["lL"])]
    need = [(2 * ld["aT"]).bit_length(), (2 * ld["aY"]).bit_length()]
    for L, l in guards:
        r, c = G.maxes(w, q, L[0], L[1], s0)
        need += [l + 2, (L[1][0] * s0 * 2 ** l * r * c).bit_length()]
    width = max(need)
    width += (-width) % 8
    return dict(P=PP, q=q, s0=s0, width=width, Lb=Lb, Lw=Lw, Lu=Lu, LU0=LU0, b=b, aW=aW, aL=aL, ls=ls, loads=ld)


def load_mag(data):
    """The inputs of the packed Gram and torsion stages of the MAG certificate (`gen_cert.load`'s dict)."""
    d = json.load(open(os.path.join(data, "mag_cert.json")))
    B = A.FixedB(P)
    Wm = M.Weight(F(d["weight"][0]), F(d["weight"][1]))
    w = Wm.w
    pe_ = d["piEnc"]
    pe = A.PiEnclosure(int(pe_["centre"]), int(pe_["rad"]), int(pe_["machinK"]), int(pe_["machinJ"]))

    def rpoly(x):
        return M.RealPoly(int(x["zero"]), [(tuple(k), (int(c[0]), int(c[1]))) for k, c in x["half"]])
    e = d["emb"]
    K = M.Embedding(e["angleDeg"], [rpoly(x) for x in e["angle"]], e["actionDeg"], [rpoly(x) for x in e["action"]])
    pr = {k: F(v) for k, v in d["params"].items()}
    box = [(F(c), F(r)) for c, r in d["freqBox"]]
    s = pr["s"]
    sigT_mu, sigB_mu = pr["sT"] - pr["mu"], pr["sB"] - pr["mu"]

    def entry(m):
        assert m.deg == 0
        mt = SP.toMants(B, P, m.poly)
        assert mt is not None
        return mt[0], mt[1], F(m.rad, 2 ** P)
    gm = {}
    for r in range(2 * n):
        for a in range(n):
            gm[(r, a)] = entry(C.dkAngleModel(B, n, K, Wm, pe, r, a) if r < n
                               else C.dkActionModel(B, n, K, Wm, pe, r - n, a))
    d2 = [entry(C.d2kModel(B, n, K, Wm, pe, r, j, l)) for r in range(2 * n) for j in range(n) for l in range(n)]
    Bpolys = [[[(tuple(k), (int(c[0]), int(c[1]))) for k, c in d["gramInv"][i][j]] for j in range(n)]
              for i in range(n)]
    db = T.gram_core(B, n, P, Q, w, gm, Bpolys, sigB_mu)
    assert db is not None, "the packed Gram core fails"
    eps = C.gramInvRadius(B, db)
    assert eps is not None
    tinv = [[(int(z[0]), int(z[1])) for z in row] for row in d["torsInv"]]
    fc = [T.C_round(s * box[l][0] * 2 ** P) for l in range(n)]
    mx = lambda es: max([1] + [abs(v) for e_ in es for _, v in e_[0] + e_[1]])
    p2 = lambda x: 2 ** x.bit_length()
    dummy = ([], [], F(0))
    return dict(B=B, Wm=Wm, w=w, pe=pe, K=K, params=pr, box=box, s=s, sigT_mu=sigT_mu, sigB_mu=sigB_mu, gm=gm,
                d2=d2, ax=[dummy] * (4 * n * n), d1=[dummy] * (2 * n), Bpolys=Bpolys, db=db, eps=eps, tinv=tinv,
                fc=fc, bD=p2(mx(d2)), bF=p2(max(abs(v) for v in fc)), bK=2 ** max(mx(gm.values()).bit_length(), 1),
                L1=G.box([(0, 0)] + [k for e_ in gm.values() for k, _ in e_[0] + e_[1]]))


def jet_nodes(cache, slots):
    """The wanted nodes of a MAG jet chain (`mag_jet.py`'s mirror cache): slot -> (poly, radius, norm bound, load)."""
    ck = pickle.load(open(cache, "rb"))
    bk, S = ck["bk"], ck["S"]
    return ck, bk, S


def lay(hk, hl, w):
    return JG.Lay((-hk, -hl), (2 * hk + 1, 2 * hl + 1), 4 * hl + 1, w)


def nodes_of(cache, box, slots):
    ck = pickle.load(open(cache, "rb"))
    bk, S = ck["bk"], ck["S"]
    L = lay(box[0], box[1], bk.w)
    out = {}
    LU0 = JG.Lay((0, 0), (1, 1), 4 * box[1] + 1, bk.w)
    for j in slots:
        nd = S[j]
        assert nd.e == P, (j, nd.u, nd.e)
        if nd.u:                       # a constant, lifted to the box (`jetSlotsL`, JetLift.lean)
            out[j] = (R.join(JG.unpack(LU0, nd.x[0]), JG.unpack(LU0, nd.x[1])), nd.r, nd.nb,
                      JG.mul_load(LU0, L, nd.A, 1))
        else:
            out[j] = (R.join(JG.unpack(L, nd.x[0]), JG.unpack(L, nd.x[1])), nd.r, nd.nb, nd.A)
    return out, bk.w


def compute_j(D, low, low_cache):
    """`gen_cert.compute_j` for MAG: the rounded torsion with the Low jet's `DX_H ∘ K`, `DH ∘ K` nodes."""
    hk, hl = low["box"]
    J = low["jet"]
    d1, d2 = J["d1"], J["d2"]
    swap = lambda a: a + n if a < n else a - n
    dxh = lambda a, b: d2[swap(a)][b]
    wanted = d1 + [x for row in d2 for x in row]
    nodes, wj = nodes_of(low_cache, (hk, hl), sorted(set(wanted)))
    ctx = R.Ctx(D["w"], Q, P)
    geo = RGeo(hk, hl, 4 * hl + 1)
    for key in D["gm"]:
        for k, _ in D["gm"][key][0] + D["gm"][key][1]:
            assert abs(k[0]) <= hk and abs(k[1]) <= hl, ("DK key outside the torsion box", k)
    K, Bm, D2, Fl, _, _ = R.inputs(ctx, D, P)
    Am = {}
    for a in range(2 * n):
        for b in range(2 * n):
            p, r, nb, _ = nodes[dxh(a, b)]
            Am[(a, b)] = (p if a < n else R.cscale(p, -1), r, nb)
    D1 = {(0, a): nodes[d1[a]][:3] for a in range(2 * n)}
    memos, Tm, Ym, _ = R.chain(ctx, geo, K, Bm, D2, Fl, Am, D1, n, P)
    mx = max(abs(x) for m in memos.values() for p in m[0].values() for v in p.values() for x in v)
    CT = [[R.centre(Tm[(i, j)][0], 2 * P) for j in range(n)] for i in range(n)]
    RT = [[F(Tm[(i, j)][1], 2 ** P) for j in range(n)] for i in range(n)]
    CY = [R.centre(Ym[(0, j)][0], 2 * P) for j in range(n)]
    RY = [F(Ym[(0, j)][1], 2 ** P) for j in range(n)]
    ok, info = R.final_mirror(ctx, D, CT, RT, CY, RY, D["tinv"], D["sigT_mu"], P)
    print("torsion: node terms", {k: sum(len(v) for v in m[0].values()) for k, m in memos.items()},
          "max mantissa bits", mx.bit_length())
    print("torsion final (mirror)", ok, info)
    bA = max(nodes[j][3] for j in wanted)
    rb = rr_book(P, Q, D["w"], hk, hl, dict(bK=D["bK"], bB=2 ** 132, bD=D["bD"], bA=bA, bF=D["bF"],
                                            bR=2 ** max(1, mx.bit_length())))
    if rb["width"] < wj:
        rb["width"] = wj
    return dict(D=D, ctx=ctx, rb=rb, memos=memos, K=K, Tm=Tm, CT=CT, RT=RT, CY=CY, RY=RY, info=info, ok=ok,
                jet=dict(d1=d1, d2=d2, wanted=wanted, bA=bA, width=wj))


def frames(S, R_claim):
    mv = FR.mirror(S)
    B = S["ctx"].B
    cl = {k: F(R_claim[k]) for k in ("bL", "bN", "bNt", "bT")}
    ok = dict(L=all(B.ble(x, B.ofRatDown(cl["bL"])) for x in mv["colL"]),
              N=all(B.ble(x, B.ofRatDown(cl["bN"])) for x in mv["rowN"]) and
              all(B.ble(x, B.ofRatDown(cl["bNt"])) for x in mv["colN"]),
              T=mv["guardT"] and all(B.ble(x, B.ofRatDown(cl["bT"])) for x in mv["rowT"]))
    val = lambda x: F(x, 2 ** P)
    edges = dict(L=val(max(mv["colL"])), N=val(max(mv["rowN"])), Nt=val(max(mv["colN"])), T=val(max(mv["rowT"])))
    return dict(claims=cl, ok=ok, edges=edges)


def inv_energy(S, full, full_cache):
    """`gen_cert.inv_energy` for MAG (`ivRowOk` per coordinate, `enOk`)."""
    D, ctx = S["D"], S["ctx"]
    B = ctx.B
    J = full["jet"]
    v0, d1 = J["v0"], J["d1"]
    nodes, _ = nodes_of(full_cache, full["box"], [v0] + d1)
    box, s, K = D["box"], D["s"], S["K"]
    err, E0 = D["params"]["err"], D["params"]["E0"]
    fc = [T.C_round(s * box[l][0] * 2 ** P) for l in range(n)]
    fr = [abs(s) * box[l][1] + abs(s * box[l][0] - F(fc[l], 2 ** P)) for l in range(n)]
    swap = lambda a: a + n if a < n else a - n
    rows = []
    for a in range(2 * n):
        p, r, _, _ = nodes[d1[swap(a)]]
        x = R.cscale(p if a < n else R.cscale(p, -1), 2 ** P)
        for l in range(n):
            x = R.cadd(x, R.cscale(K[(a, l)][0], -fc[l]))
        rad = B.upAdd(r, M.sumUp(B, [ctx.pmulRad(K[(a, l)][2], K[(a, l)][1], B.ofRatUp(F(abs(fc[l]), 2 ** P)),
                                                 B.ofRatUp(fr[l])) for l in range(n)]))
        tot = B.upAdd(ctx.pnorm(x, 2 * P), rad)
        rows.append(dict(value=float(F(tot, 2 ** P)), radius=float(F(rad, 2 ** P)),
                         ok=B.ble(tot, B.ofRatDown(err))))
    p0, r0, _, _ = nodes[v0]
    re0, im0 = p0.get((0, 0), (0, 0))
    ev = B.upAdd(B.ofRatUp(abs(F(re0, 2 ** P) - E0) + abs(F(im0, 2 ** P))), r0)
    return dict(err=float(err), rows=rows, energy=dict(value=float(F(ev, 2 ** P)), ok=B.ble(ev, B.ofRatDown(err))))


def main():
    data, lowj, lowc, fullj, fullc, out = sys.argv[1:7]
    low, full = json.load(open(lowj)), json.load(open(fullj))
    D = load_mag(data)
    print("gram core (mirror):", [float(F(x, 2 ** P)) for x in D["db"]], "eps", float(F(D["eps"], 2 ** P)),
          "DK box", D["L1"])
    S = compute_j(D, low, lowc)
    wit = json.load(open(os.path.join(data, "mag_witness.json")))[0]["witness"]
    fr = frames(S, wit["R"])
    print("frames (mirror):", fr["ok"], {k: float(v) for k, v in fr["edges"].items()},
          {k: float(v) for k, v in fr["claims"].items()})
    ie = inv_energy(S, full, fullc)
    print("invariance (mirror):", json.dumps(ie))
    os.makedirs(out, exist_ok=True)
    pickle.dump(dict(S={k: v for k, v in S.items() if k != "ctx"}, frames=fr, inv_energy=ie),
                open(os.path.join(out, "tors.pkl"), "wb"), protocol=pickle.HIGHEST_PROTOCOL)


if __name__ == "__main__":
    main()
