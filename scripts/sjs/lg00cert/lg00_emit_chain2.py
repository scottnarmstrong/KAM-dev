#!/usr/bin/env python3
"""LG00-CERT: the composition chains as packed pieces (untrusted tooling).

For each chain (cfgFull, cfgLow), from a generator state and the segment plan (lg00_chain.plan):
  * the ledger and the checkpoint (lg00_emit_chain.emit, data only: L, P, K, Ckpt modules);
  * one piece per segment, packed with lg00_emit_stage's packer into theorem modules <Tag>.T<i> (data <Tag>.D<i>):
      R  regular: segOk ... j = true by decide +kernel
      P  product: segOk_of_partsSegOk from shard groups and chunked real parts (Kernel/PartMemo, DecodeChunks)
      X  character witness: its two exp residuals from memoized parts, its radius (charWitRadius_eq), and the
         one-op check with the radius given (segOk_of_oneSegOk, composeStep_char_R) (Kernel/WitMemo)
      Q  sqrt witness: its square from memoized parts, its radius, the one-op check (composeStep_sqrt_R)
      I  inv witness: its product from memoized parts, its radius, the one-op check (composeStep_inv_R)
  * the plan check in chunks (Kernel/PlanSplit: planOk_of_parts), the wanted checks;
  * the chain theorem lg00Compose<Tag> (ComposeCkpt.compose_eq), the segments assembled by range trees
    (Kernel/Ranges) in sub-assemblies of RANGE segments.
Usage: python3 -I lg00_emit_chain2.py STATE.pkl BUDGET [ROOT]   (writes plans.json next to the state)
"""
import os, sys, json, pickle
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
import lg00_emit_stage as ES     # noqa: E402  (puts the mirror on the path)
import lg00_emit_chain as EC     # noqa: E402
import lg00_chain as CHN         # noqa: E402
import lg00_prune as PR          # noqa: E402
from lg00_emit_stage import LL, ED, M, W_, PE, EMB, by_decide   # noqa: E402

ENV = os.environ.get
C_CALL = float(ENV("LG00_C_CALL", "0.0003"))      # kernel s per backend call (pilot: 0.18-0.30 ms)
C_SCAN = float(ENV("LG00_C_SCAN", "8e-6"))        # kernel s per segment test of the plan scans (pilot)
PLAN_TESTS = int(ENV("LG00_PLAN_TESTS", "250000"))   # segment tests per plan chunk (kernel memory ~5 kB each)
RANGE = int(ENV("LG00_RANGE", "128"))             # segments per sub-assembly
LATE = int(ENV("LG00_LATE", "6000"))              # regular segments from this slot on get a module of their own


def fx(m):
    return "(%s : LGF)" % ED.fx(m)


def tree(lo, hi, leaf):
    if hi - lo == 1:
        return "(range_one %d %s)" % (lo, leaf(lo))
    mid = (lo + hi) // 2
    return "(range_join %d %s %s)" % (mid, tree(lo, mid, leaf), tree(mid, hi, leaf))


def chunks_by(weights, target):
    """consecutive chunk sizes with total weight about `target` each."""
    out, cur, w = [], 0, 0.0
    for x in weights:
        if cur and w + x > target:
            out.append(cur)
            cur, w = 0, 0.0
        cur += 1
        w += x
    if cur:
        out.append(cur)
    return out


def residual_value(S, name, cfgw, g0, E, j):
    """the mirror's expResidualUp with the recorded product of the residual."""
    prods = S["prods"][name]
    orig = M.polyProduct
    M.polyProduct = lambda B, W, cfg, key, a, b: prods[tuple(cfg.full_key(key))][2]
    try:
        B, W = S["c"].B, S["c"].weight
        return M.expResidualUp(B, W, cfgw, g0, E, M.supNormUp(B, W, E), j)
    finally:
        M.polyProduct = orig


def emit_chain(S, P, root):
    name = P["name"]
    tag = EC.tag_of(name)
    ns = "KAM.LG00Cert." + tag
    files = EC.emit(S, P, root, theorems=False)
    st = ES.Stage(S, root, tag)
    c = st.c
    B, Wt, pe = st.B, st.W, st.pe
    cfgx = "lg00Cert.%s" % name
    cfgo = getattr(c, name)
    book = {tuple(k): a for k, a in S["advice"][name]}
    prods = S["prods"].get(name, {})
    pairs, metas, prog = S["pairs"][name], S["metas"][name], S["prog"]
    calls = S.get("calls", {}).get(name, {})
    Ck = "lg00Ckpt%s" % tag
    ARGS = "2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight %s lg00Cert.piEnc" % cfgx
    X = [ns + ".Ckpt", "KAM.LG00Cert.Kernel.WitMemo", "KAM.LG00Cert.Kernel.PlanSplit", "KAM.LG00Cert.Kernel.SegFast",
         "Mathlib.Data.Fin.VecNotation"]
    wkeys = [tuple(k) for k, _ in c.wit.charWit]
    segkeys = []

    def seg_head(j):
        return ["theorem lg00Seg%s_%d :" % (tag, j)] + LL.wrap("%s.segOk %s %d = true" % (Ck, ARGS, j),
                                                               indent="    ")

    def slot_poly(a):
        return "(%s.slotPair lg00Cert.weight %d).1.poly" % (Ck, a)

    for j, s in enumerate(P["segs"]):
        kind, i = s["kind"], s["start"]
        if kind == "R":
            act = set(s["live"]) | {x for x in range(s["start"], s["stop"]) if prog[x][0] in CHN.FALLIBLE}
            cost = C_CALL * sum(calls.get(x, 0) + 200 for x in act) + 0.5
            body = seg_head(j)[:-1] + [seg_head(j)[-1] + " := by", "  rw [segOk_eq_fast]", "  decide +kernel"]
            # the kernel's slot reads walk the seed's slot list (one entry per earlier slot): memory grows with the
            # position (L = 20: one segment at slot 7000+ 5.3 GB charged, two 6.2 GB); late segments go alone
            mem = ES.M_SEG * (cost - 0.5) / (C_CALL * 40000) + 0.1
            if s["start"] >= LATE:
                mem = ES.MEMB + 0.1
            segkeys.append(st.piece("S%d" % j, "segment", cost, [], [], body, X, mem=mem))
        elif kind == "P":
            _, a, b = prog[i]
            d = st.parts("p%d" % j, cfgx, [0, i], book.get((0, i)), slot_poly(a), slot_poly(b),
                         pairs[a][0].poly, pairs[b][0].poly, extra=X)
            assert d is not None, "segment %d: not a packed product" % j
            vthm = "lg00%sSv_%d" % (tag, j)
            vk = st.dec("Sv%d" % j, vthm, "partsSegOk %s lg00Jet.prog.ops lg00Cert.weight %s %d %d %d %s = true" % (
                Ck, cfgx, j, a, b, d["R"]), ES.C_PROD * 2, d["data"], (), X)
            body = seg_head(j)[:-1] + [seg_head(j)[-1] + " :="] + [
                "  segOk_of_partsSegOk (C := %s) (n := 2) (ops := lg00Jet.prog.ops)" % Ck,
                "    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)",
                "    (cfg := %s) (pe := lg00Cert.piEnc) (j := %d)" % (cfgx, j),
                "    (a := %d) (b := %d) (len := %d)" % (a, b, i)] + \
                LL.wrap("(G := %s)" % d["G"], indent="    ") + LL.wrap("(R := %s)" % d["R"], indent="    ") + \
                ["    (by decide +kernel)"] + LL.wrap(d["hcov"], indent="    ") + LL.wrap(d["hg"], indent="    ") + \
                LL.wrap(d["hR"], indent="    ") + ["    " + vthm]
            segkeys.append(st.piece("S%d" % j, "segment", 0.3, d["data"], d["deps"] + [vk], body, X))
        elif kind == "X":
            k = tuple(prog[i][1])
            kk = M.normKey(B, 2, c.emb, k)
            own = tuple(kk) in wkeys
            kc = tuple(kk) if own else tuple(-x for x in kk)
            ci = wkeys.index(kc)
            E, ph, po = c.wit.charWit[ci][1]
            new = metas[i + 1][3][:len(metas[i + 1][3]) - len(metas[i][3])]
            r = next(e[1][1] for e in new if tuple(e[0]) == kc)
            idx = len(c.wit.expWit) + ci
            cfgw_x = "(%s.forWitness 1 (lg00Cert.wit.expWit.length + %d))" % (cfgx, ci)
            cfgw = cfgo.forWitness(1, idx)
            KEY = "(lg00Cert.emb.normKey 2 %s)" % LL.key(k) if own else \
                "((lg00Cert.emb.normKey 2 %s).map Neg.neg)" % LL.key(k)
            g0 = M.charPhaseModel(B, 2, c.emb, Wt, pe, kc)
            Ep = "lg00CharP%d" % ci
            res_thms, res_keys, rsv = [], [], []
            for jj in range(2):
                a_, b_, _ = prods[(1, idx, jj)]
                ap, bp = M.itemsPoly(M.derivItems(B, jj, g0.poly)), M.negP(B, E)
                assert list(a_) == list(ap) and list(b_) == list(bp), "residual operands differ"
                d = st.parts("x%d_%d" % (j, jj), cfgw_x, [1, jj], book.get((1, idx, jj)),
                             "itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc %s).poly.terms."
                             "filterMap (derivItem %d))" % (KEY, jj), "%s.negP" % Ep, ap, bp, extra=X)
                rs = residual_value(S, name, cfgw, g0.poly, E, jj)
                rsv.append(rs)
                th = "lg00%sRes_%d_%d" % (tag, j, jj)
                g0x = "(charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc %s).poly" % KEY
                vthm = "lg00%sResv_%d_%d" % (tag, j, jj)
                vk = st.dec("Xv%d_%d" % (j, jj), vthm, (
                    "((polyProductParts %s [1, %d] (itemsPoly (%s.terms.filterMap (derivItem %d))) %s.negP %s).map "
                    "(expResidualOf lg00Cert.weight %s %s (%s.supNormUp lg00Cert.weight) %d)) = some %s" % (
                        cfgw_x, jj, g0x, jj, Ep, d["R"], g0x, Ep, Ep, jj, fx(rs))), ES.C_PROD * 2, d["data"], (), X)
                body = ["theorem %s :" % th] + LL.wrap(
                    "expResidualUp lg00Cert.weight %s (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc "
                    "%s).poly %s (%s.supNormUp lg00Cert.weight) %d = %s :=" % (cfgw_x, KEY, Ep, Ep, jj, fx(rs)),
                    indent="    ") + ["  expResidualUp_eq_of_parts"] + LL.wrap("(G := %s)" % d["G"], indent="    ") + \
                    LL.wrap("(R := %s)" % d["R"], indent="    ") + LL.wrap(d["hcov"], indent="    ") + \
                    LL.wrap(d["hg"], indent="    ") + LL.wrap(d["hR"], indent="    ") + ["    " + vthm]
                res_keys.append(st.piece("Xr%d_%d" % (j, jj), "residual", 0.3, d["data"], d["deps"] + [vk], body,
                                         X))
                res_thms.append(th)
            rad = "lg00%sRad_%d" % (tag, j)
            rsx = "(fun j => [%s, %s].getD j (CertArith.ofInt 0))" % (fx(rsv[0]), fx(rsv[1]))
            rvthm = "lg00%sRadv_%d" % (tag, j)
            rvk = st.dec("Xwv%d" % j, rvthm, "expWitnessRadiusR 2 lg00Cert.weight %s (charPhaseModel 2 lg00Cert.emb "
                         "lg00Cert.weight lg00Cert.piEnc %s) ⟨%s, %d, %d⟩ %s = some %s" % (
                             cfgw_x, KEY, Ep, ph, po, rsx, fx(r)), ES.C_HEAD * 2, (), (), X)
            body = ["theorem %s :" % rad] + LL.wrap(
                "charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight %s lg00Cert.piEnc %s = some %s :=" % (
                    cfgx, KEY, fx(r)), indent="    ") + LL.wrap(
                "charWitRadius_eq (c := %d) (E := ⟨%s, %d, %d⟩) (rs := %s) "
                "(findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 %s %s) %s" % (
                    ci, Ep, ph, po, rsx, res_thms[0], res_thms[1], rvthm), indent="  ")
            rk = st.piece("Xw%d" % j, "radius", 0.5, [], res_keys + [rvk], body, X)
            h_own = "(WitRadiusIs.of_radius %s)" % rad
            h_none = "(WitRadiusIs.of_none (by decide +kernel))"
            Fx = "charStepR 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight %s %s %s %s" % (Ck, LL.key(k), fx(r), fx(r))
            svthm = "lg00%sSv_%d" % (tag, j)
            svk = st.dec("Sv%d" % j, svthm, "oneSegOk %s lg00Jet.prog.ops lg00Cert.weight %d (.char %s) (%s) = true" % (
                Ck, j, LL.key(k), Fx), ES.C_HEAD, (), (), X)
            body = seg_head(j)[:-1] + [seg_head(j)[-1] + " :="] + LL.wrap(
                "segOk_of_oneSegOk (op := .char %s) (F := %s) (fun s m _ _ => composeStep_char_R %s %s s m) %s" % (
                    LL.key(k), Fx, h_own if own else h_none, h_none if own else h_own, svthm), indent="  ")
            segkeys.append(st.piece("S%d" % j, "segment", 0.3, [], [rk, svk], body, X))
        elif kind in ("Q", "I"):
            _, a = prog[i]
            r = pairs[i][0].rad
            ni = metas[i][2]
            rad = "lg00%sRad_%d" % (tag, j)
            if kind == "Q":
                w = next(x for x, e in enumerate(c.wit.sqrtWit) if e[0] == i)
                Sp = c.wit.sqrtWit[w][1][0]
                SW = "(lg00Cert.wit.sqrtWit.getD %d (0, ⟨⟨[]⟩, 0, 0⟩)).2" % w
                cfgw_x = "(%s.forWitness 3 %d)" % (cfgx, i)
                d = st.parts("q%d" % j, cfgw_x, [3], book.get((3, i)), "(SqrtWitness.model %s).poly" % SW,
                             "(SqrtWitness.model %s).poly" % SW, Sp, Sp, extra=X)
                vstmt = ("((mulParts lg00Cert.weight %s [3] (SqrtWitness.model %s) (SqrtWitness.model %s) %s).bind "
                         "(sqrtRadiusOf 2 lg00Cert.weight %s (CertModel.toDeg lg00Cert.weight lg00Cert.piEnc 0 "
                         "(%s.slotPair lg00Cert.weight %d).1) %s)) = some %s" % (
                             cfgw_x, SW, SW, d["R"], cfgw_x, Ck, a, SW, fx(r)))
                stmt = ("((lg00Cert.wit.sqrtWit.find? (fun e => e.1 == %d)).bind fun e => sqrtWitnessRadius 2 "
                        "lg00Cert.weight %s (CertModel.toDeg lg00Cert.weight lg00Cert.piEnc 0 (%s.slotPair "
                        "lg00Cert.weight %d).1) e.2) = some %s :=" % (i, cfgw_x, Ck, a, fx(r)))
                head = "sqrtRad_of_find (e := lg00Cert.wit.sqrtWit.getD %d (0, ⟨⟨[]⟩, 0, 0⟩)) rfl" % w
                lem, step, F_ = "sqrtWitnessRadius_eq_of_parts", "composeStep_sqrt_of", \
                    "sqrtStepR lg00Cert.wit lg00Cert.weight %s %s" % (Ck, fx(r))
            else:
                Qp = c.wit.invWit[ni]
                Qx = "(lg00Cert.wit.invWit.getD %d ⟨[]⟩)" % ni
                cfgw_x = "(%s.forWitness 2 %d)" % (cfgx, ni)
                d = st.parts("i%d" % j, cfgw_x, [2], book.get((2, ni)), Qx, slot_poly(a), Qp, pairs[a][0].poly,
                             extra=X)
                sp = "(%s.slotPair lg00Cert.weight %d).1" % (Ck, a)
                vstmt = ("((mulParts lg00Cert.weight %s [2] (CertModel.mk 0 %s (CertArith.ofInt 0)) (CertModel.mk 0 "
                         "%s.poly %s.rad) %s).bind (invRadiusOf lg00Cert.weight %s)) = some %s" % (
                             cfgw_x, Qx, sp, sp, d["R"], Qx, fx(r)))
                stmt = ("(lg00Cert.wit.invWit[%d]?.bind fun Q => invWitnessRadius 2 lg00Cert.weight %s (%s.slotPair "
                        "lg00Cert.weight %d).1 Q) = some %s :=" % (ni, cfgw_x, Ck, a, fx(r)))
                head = "invRad_of_get (Q := lg00Cert.wit.invWit.getD %d ⟨[]⟩) rfl" % ni
                lem, step, F_ = "invWitnessRadius_eq_of_parts", "composeStep_inv_of", \
                    "invStepR lg00Cert.wit lg00Cert.weight %s %d %s" % (Ck, a, fx(r))
            assert d is not None
            rvthm = "lg00%sRadv_%d" % (tag, j)
            rvk = st.dec("%swv%d" % (kind, j), rvthm, vstmt, ES.C_PROD, d["data"], (), X)
            body = ["theorem %s :" % rad] + LL.wrap(stmt, indent="    ") + ["  " + head] + \
                ["    (%s" % lem] + LL.wrap("(G := %s)" % d["G"], indent="      ") + \
                LL.wrap("(R := %s)" % d["R"], indent="      ") + LL.wrap(d["hcov"], indent="      ") + \
                LL.wrap(d["hg"], indent="      ") + LL.wrap(d["hR"], indent="      ") + ["      %s)" % rvthm]
            rk = st.piece("%sw%d" % (kind, j), "radius", 0.3, d["data"], d["deps"] + [rvk], body, X)
            op = ".sqrt %d" % a if kind == "Q" else ".inv %d" % a
            svthm = "lg00%sSv_%d" % (tag, j)
            svk = st.dec("Sv%d" % j, svthm, "oneSegOk %s lg00Jet.prog.ops lg00Cert.weight %d (%s) (%s) = true" % (
                Ck, j, op, F_), ES.C_HEAD, (), (), X)
            body = seg_head(j)[:-1] + [seg_head(j)[-1] + " :="] + LL.wrap(
                "segOk_of_oneSegOk (op := %s) (F := %s) (%s (j := %d) (len := %d)%s %s (by decide +kernel)) %s" % (
                    op, F_, step, j, i, " (nInv := %d)" % ni if kind == "Q" else "", rad, svthm), indent="  ")
            segkeys.append(st.piece("S%d" % j, "segment", 0.3, [], [rk, svk], body, X))
        else:
            raise ValueError(kind)
    # the plan check in chunks
    nseg = len(P["segs"])
    hd = st.piece("PlanHd", "plan", 1.0, [], [], ["theorem lg00Plan%sHd :" % tag] + by_decide(
        LL.wrap("planHeadOk %s lg00Jet.prog.ops.length = true" % Ck, indent="    ")), X)
    ss = chunks_by([nseg * max(1, len(s["imports"])) for s in P["segs"]], PLAN_TESTS)
    ls = chunks_by([nseg] * len(P["ledger"]), PLAN_TESTS)
    pk, sth, lth = [hd], [], []
    for nm, sizes, fn, field, out in (("S", ss, "segImpOk", "segs", sth), ("L", ls, "ledExpOk", "ledger", lth)):
        lo = 0
        for q, sz in enumerate(sizes):
            th = "lg00Plan%s%s_%d" % (tag, nm, q)
            pk.append(st.piece("Plan%s%d" % (nm, q), "plan", C_SCAN * PLAN_TESTS, [], [], ["theorem %s :" % th] + by_decide(
                LL.wrap("((%s.%s.drop %d).take %d).all (%s %s) = true" % (Ck, field, lo, sz, fn, Ck),
                        indent="    ")), X))
            out.append(th)
            lo += sz

    def chain_of(ths):
        t = "ChunkAll.nil"
        for x in reversed(ths):
            t = "(ChunkAll.cons %s %s)" % (x, t)
        return t
    body = ["theorem lg00Plan%s : %s.planOk lg00Jet.prog.ops.length = true :=" % (tag, Ck)] + LL.wrap(
        "planOk_of_parts (ss := %s) (ls := %s) lg00Plan%sHd %s (by decide +kernel) %s (by decide +kernel)" % (
            LL.key(ss), LL.key(ls), tag, chain_of(sth), chain_of(lth)), indent="  ")
    plan = st.piece("Plan", "plan", 1.0, [], pk, body, X)
    wanted = "d1Slots 2 lg00Jet" if name == "cfgFull" else "torsionSlots 2 lg00Jet"
    body = ["theorem lg00Want%s : %s.wantedOk (%s) = true := by" % (tag, Ck, wanted), "  decide +kernel"]
    if name == "cfgFull":
        body += ["", "theorem lg00WantE%s : %s.wantedOk [lg00Jet.v0] = true := by" % (tag, Ck), "  decide +kernel"]
    want = st.piece("Want", "plan", 2.0, [], [], body, X + ["KAM.Certificate.Torsion.Models"])
    # the segments: sub-assemblies, then the chain theorem
    Pj = "(P := fun j => %s.segOk %s j = true)" % (Ck, ARGS)
    subs, sub_ths = [], []
    for q, lo in enumerate(range(0, nseg, RANGE)):
        hi = min(nseg, lo + RANGE)
        th = "lg00SegsOk%s_%d" % (tag, q)
        body = ["theorem %s : ∀ j, %d ≤ j → j < %d → %s.segOk %s j = true :=" % (th, lo, hi, Ck, ARGS)] \
            if len("theorem %s : ∀ j, %d ≤ j → j < %d → %s.segOk %s j = true :=" % (th, lo, hi, Ck, ARGS)) <= 100 \
            else ["theorem %s :" % th] + LL.wrap("∀ j, %d ≤ j → j < %d → %s.segOk %s j = true :=" % (
                lo, hi, Ck, ARGS), indent="    ")
        body += LL.wrap(tree(lo, hi, lambda x: "lg00Seg%s_%d" % (tag, x)), indent="  ")
        subs.append(st.piece("Segs%d" % q, "assembly", 0.5 + 0.01 * (hi - lo), [], segkeys[lo:hi], body, X))
        sub_ths.append((lo, hi, th))

    def top(a, b):
        if b - a == 1:
            return sub_ths[a][2]
        m = (a + b) // 2
        return "(range_join %s %d %s %s)" % (Pj, sub_ths[m][0], top(a, m), top(m, b))
    body = ["/-- Every segment of the %s chain passes (the `hseg` of the landed assembly templates). -/" % name,
            "theorem lg00SegsAll%s :" % tag] + LL.wrap(
        "∀ j < %s.segs.length, %s.segOk %s j = true :=" % (Ck, Ck, ARGS), indent="    ") + LL.wrap(
        "fun j hj => forall_lt_of_range %s j ((by decide +kernel : %s.segs.length = %d) ▸ hj)" % (
            top(0, len(sub_ths)), Ck, nseg), indent="  ")
    segsall = st.piece("SegsAll", "assembly", 1.0, [], subs, body, X)
    body = ["theorem lg00Compose%s :" % tag] + LL.wrap(
        "Slp.compose 2 lg00Jet.prog lg00Cert.emb lg00Cert.wit lg00Cert.weight %s lg00Cert.piEnc (%s) = some ((%s).map "
        "fun i => (%s.slotPair lg00Cert.weight i).1) :=" % (cfgx, wanted, wanted, Ck), indent="    ") + LL.wrap(
        "ComposeCkpt.compose_eq 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight %s lg00Cert.piEnc %s lg00Plan%s "
        "lg00SegsAll%s lg00Want%s" % (cfgx, Ck, tag, tag, tag), indent="  ")
    st.piece("Compose", "assembly", 2.0, [], [segsall, plan, want], body,
             X + ["KAM.Certificate.Torsion.Models", "KAM.CertificateSharp.Kernel.SegChain"])
    st.flush()
    st.files = files + st.files
    return st


if __name__ == "__main__":
    S = pickle.load(open(sys.argv[1], "rb"))
    budget = int(sys.argv[2])
    root = sys.argv[3] if len(sys.argv) > 3 else ROOT
    plans = {}
    for name in ("cfgFull", "cfgLow"):
        P = CHN.plan(S, name, PR.wanted_of(S["J"], name), budget)
        print(name, P["stats"])
        st = emit_chain(S, P, root)
        kinds = {}
        for _, k, _ in st.mods:
            kinds[k] = kinds.get(k, 0) + 1
        print("  %d files, %d theorem modules, est. %.0f kernel s" % (len(st.files), len(st.mods),
                                                                     sum(x[2] for x in st.mods)))
        with open(os.path.join(os.path.dirname(sys.argv[1]), "chain_%s.txt" % name), "w") as f:
            for m, k, cst in st.mods:
                f.write("%s %s %.1f\n" % (m, k, cst))
        plans[name] = dict(stats=P["stats"], segs=P["segs"], ledger=P["ledger"],
                           kind={str(k): v for k, v in P["kind"].items()})
    json.dump(plans, open(os.path.join(os.path.dirname(sys.argv[1]), "plans.json"), "w"))
