#!/usr/bin/env python3
"""LG00-CERT: the final check modules of the certificate (untrusted tooling).

Modules under KAM/LG00Cert/Final/ (generated), from a generator state and the emitted chains and stages:
  Wit            lg00RW : RefinedWit, the route-A-refined witness (classical sites), computed by SO's exact mirror
                 (scripts/spin_orbit/v2_q.py, v2_r2.py) and checked by its refinedCore mirror before emission
  RC<i>          the six parts of refinedCore (refinedCore_of), and RefinedCore
  HC_<part>      the parts of hamClaimOk on the ball checkpoints (Kernel/Bridges.lean), and HamClaim
  Static, Embedding, InvRow<a> (a < 4), EnergyRes, Invariance (checkInvariance, checkEnergy through the cfgFull chain)
  Torsion        the jet models of the torsion from the cfgLow chain, torsionModels from the ten stages,
                 checkTorsion
  FrameL, FrameN, FrameT, Frames
  Check          checkTorusCertificateV2 routeV2All lg00Cert (route A refined, lg00RW) = true
Usage: python3 -I lg00_emit_final.py STATE.pkl [ROOT]
"""
import os, re, sys, json, glob, pickle
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
import lg00_emit_stage as ES     # noqa: E402  (puts the mirror on the path)
import lg00_route as RT          # noqa: E402
import lg00_emit_balls as EB     # noqa: E402
import lg00_emit_sites as ESI    # noqa: E402
from lg00_emit_stage import LL, rat_expr, by_decide   # noqa: E402

NSF = LL.mod("Final")
OPENS = ("KAM", "KAM.Certificate", "KAM.CertificateSharp", "KAM.CertificateSharp.V2", "CertArith")
KP, TH, J = 4, F(1, 8), 20       # LG00-T2: route A refined + certified sharp sites, kp = 4
STATE = None


def q(x):
    return "(%s)" % rat_expr(F(x)) if not LL.rat_short(F(x)) else LL.rat_short(F(x))


def home_of(root, tag, pattern):
    """the generated module of <tag> holding the declaration matching `pattern`."""
    for f in sorted(glob.glob(os.path.join(root, *LL.mod(tag).split("."), "T*.lean"))):
        if re.search(pattern, open(f).read()):
            return LL.mod("%s.%s" % (tag, os.path.basename(f)[:-5]))
    raise SystemExit("no module of %s has %s" % (tag, pattern))


def witness(S):
    """the route-A-refined witness at the certificate's parameters, checked by the exact mirror."""
    c = S["c"]
    p = {k: F(v) for k, v in c.params.items()}
    p["kappa"] = F(160000)
    p["tau"] = int(p["tau"])
    if os.environ.get("LG00_DISP"):     # the certificate's disp (lg00_emit_cert.py), which finalOkA reads
        p["disp"] = F(os.environ["LG00_DISP"])
    box = [(F(a), F(b)) for a, b in c.freqBox]
    # the claim rounded up (the generator's report next to the state; the route was evaluated with it)
    rep = json.load(open(os.path.join(os.path.dirname(STATE), "dryrun.json")))
    R = {k: F(v) for k, v in rep["claim"].items()}
    sj = ESI.sites_json()
    assert F(sj["gamma"]) == p["gamma"], "the sites' gamma is not the certificate's"
    sites = {(k[0], int(k[1])): F(v["c"]) for k, v in sj["sites"].items() if int(k[1]) < KP}
    Xs = RT.D.max_Xs("refined", p, box, KP, TH, J, R, sites)
    ok, why, w = RT.D.okB_at("refined", p, box, KP, TH, J, Xs, R, sites, detail=True)
    assert ok, why
    passes, parts = RT.V.refinedCore(2, p, box, dict(w), detail=True)
    assert passes, parts
    for s_ in range(KP):
        assert F(w["c"][s_]) == sites[("d", s_)] and F(w["cbar"][s_]) == sites[("b", s_)], "the witness's c"
    print("witness: kp %d, X* = %s" % (KP, Xs), flush=True)
    return w, R


def write(root, mod, imports, doc, body):
    lines = []
    for l in body:                      # long term lines are wrapped (continuations indented by two more)
        if len(l) > LL.WIDTH:
            ind = len(l) - len(l.lstrip(" "))
            lines += LL.wrap(l.strip(), indent=" " * ind)
        else:
            lines.append(l)
    body = lines
    return LL.write(root, NSF + "." + mod, LL.module(imports, "# LG00-CERT final: " + doc + " (generated)", body,
                                                     opens=OPENS))


def emit(S, root):
    files = []
    c = S["c"]
    w, R = witness(S)
    base = [LL.mod("Data.Cert"), LL.mod("FormatQ"), "KAM.CertificateSharp.V2.RouteAll"]
    # ---- the witness
    core = ("{ Xs := %s, kp := %d, th := %s, c := [%s], cbar := [%s], ctail := %s, sB := %s, sT := %s, sLt := %s, "
            "sN := %s, sNt := %s, t := %s, J := %d }" % (
                q(w["Xs"]), KP, q(TH), ", ".join(q(x) for x in w["c"]), ", ".join(q(x) for x in w["cbar"]),
                q(w["ctail"]), q(w["sB"]), q(w["sT"]), q(w["sLt"]), q(w["sN"]), q(w["sNt"]), q(w["t"]), J))
    rc = "{ %s }" % ", ".join("%s := %s" % (k, q(R[k])) for k in ("dh", "dx", "d2x", "d2h", "bL", "bN", "bNt", "bT"))
    sfiles, sinfo = ESI.emit(root, write)
    files += sfiles
    pairs = ", ".join("(some lg00Site_d%d, some lg00Site_b%d)" % (s_, s_) for s_ in range(KP))
    body = ["/-- The landed route-A-refined witness of `lg00Cert` with the certified sharp sites (`κ = |κ|`, the",
            "last coordinate of the sites' box). -/",
            "noncomputable def lg00RWBase : RefinedWit where", "  core :="] + LL.wrap(core, indent="    ") + \
        ["  R :="] + LL.wrap(rc, indent="    ") + ["  κ := lg00SiteKappa"] + LL.wrap("sites := [%s]" % pairs, indent="  ") + \
        ["", "/-- **The witness of `routeARefinedS`**: the sites read `-ω*` on the short reflected box. -/",
         "noncomputable def lg00RW : RefinedWitS := ⟨lg00RWBase, true, lg00SiteBox⟩"]
    files.append(write(root, "Wit", base + [NSF + ".SiteWits", "KAM.CertificateSharp.V2.RouteARefinedS"],
                       "the route-A-refined witness with sharp sites", body))
    # ---- refinedCore in six parts
    W = "lg00RW.base"
    Qn = "(%s.num 2 lg00Cert.params lg00Cert.freqBox)" % W
    parts = [
        "0 < %s.core.Xs" % W,
        "%s.wfOk = true" % Qn,
        "%s.okB (capQ %s lg00Cert.params.μ lg00Cert.params.nuRay) (initQ %s.R.bL %s.R.bN %s.R.bNt %s.R.bT "
        "lg00Cert.params.σK lg00Cert.params.σB lg00Cert.params.σT lg00Cert.params.μ) %s.core.Xs = true" % (
            Qn, Qn, W, W, W, W, W),
        "coverOk 2 (signBox lg00RW.neg lg00Cert.freqBox) lg00RW.bw = true",
        "classicalOk 2 lg00Cert.params.tau %s.core.J (%s.δ %s.core.kp) %s.ctail = true" % (W, Qn, W, Qn),
        "finalOkA %s lg00Cert.params lg00Cert.freqBox %s.core.Xs = true" % (Qn, W),
    ]
    for i, st in enumerate(parts):
        body = ["theorem lg00RC%d :" % i] + by_decide(LL.wrap(st, indent="    "))
        files.append(write(root, "RC%d" % i, [NSF + ".Wit"], "refinedCore, part %d" % i, body))
    # sitesOk: each site from its bite (literal schedule values by decide), then `sitesOk_of`
    sd = sinfo["sites"]
    lit = ESI.lit
    body = ["theorem lg00_kp : %s.kp = %d := by" % (Qn, KP), "  decide +kernel", "",
            "theorem lg00_nτ : %s.n = 2 ∧ %s.τ = 1 ∧ lg00Cert.params.γ = lg00SiteGamma := by" % (Qn, Qn),
            "  decide +kernel"]
    for s_ in range(KP):
        for kind, sched, cl, sel in (("d", "δ", "c", "1"), ("b", "b", "cbar", "2")):
            nm = "%s%d" % (kind, s_)
            b, c = sd[nm][0], sd[nm][1]
            body += ["", "theorem lg00SiteOk_%s :" % nm]
            body += LL.wrap("siteOk %s.n %s.τ %s.core.J lg00RW.bw %s.κ lg00Cert.params.γ (%s.%s %d) (%s.%s.getD %d 0) "
                            "(%s.sites.getD %d (none, none)).%s = true := by" % (
                                Qn, Qn, W, W, Qn, sched, s_, Qn, cl, s_, W, s_, sel), indent="    ")
            body += ["  obtain ⟨hn, hτ, hγ⟩ := lg00_nτ",
                     "  have hb : %s.%s %d = %s := by decide +kernel" % (Qn, sched, s_, lit(b)),
                     "  have hc : %s.%s.getD %d 0 = %s := by decide +kernel" % (Qn, cl, s_, lit(c)),
                     "  rw [hn, hτ, hγ, hb, hc]",
                     "  exact siteOk_some_of lg00_clock lg00Bite_%s" % nm]
    body += ["", "/-- **The certified sharp sites** of the witness. -/", "theorem lg00_sitesOk :"]
    body += LL.wrap("sitesOk %s %s.core.J lg00RW.bw %s.κ lg00Cert.params.γ %s.sites = true := by" % (Qn, W, W, W),
                    indent="    ")
    body += ["  apply sitesOk_of", "  intro s hs", "  rw [lg00_kp] at hs", "  interval_cases s"]
    body += ["  · exact ⟨lg00SiteOk_d%d, lg00SiteOk_b%d⟩" % (s_, s_) for s_ in range(KP)]
    files.append(write(root, "SitesOk", [NSF + ".Wit", NSF + ".SiteClock"] + [NSF + ".SiteS_" + x for x in ESI.SMALL] +
                       [NSF + ".Site_" + x for x in ESI.LARGE] +
                       ["Mathlib.Tactic.IntervalCases"], "the certified sites of the witness", body))
    body = ["theorem lg00_refinedCore : refinedCoreS 2 lg00Cert.params lg00Cert.freqBox lg00RW = true :=",
            "  refinedCoreS_of lg00RC0 lg00RC1 lg00RC2 lg00RC3 lg00_sitesOk lg00RC4 lg00RC5"]
    files.append(write(root, "RefinedCore", [NSF + ".RC%d" % i for i in range(6)] + [NSF + ".SitesOk"],
                       "refinedCoreS", body))
    # ---- the claim on the ball checkpoints
    bs = EB.BS % EB.N_CHUNKS[0]
    jobs = [("d1sum", "d1sum", "lg00RW.base.R.dh", ""), ("d2rows", "d2rows", "lg00RW.base.R.dx", "")] + \
        [("d3row%d" % a, "d3row", "lg00RW.base.R.d2x", str(a)) for a in range(4)] + [("d2sum", "d2sum", "lg00RW.base.R.d2h", "")]
    for nm, basep, M, a in jobs:
        stmt = EB.PARTS[basep].format(M=M, a=a) % EB.SM
        body = ["theorem lg00HC_%s :" % nm] + ["    " + l for l in stmt.replace("slotMagQ bs", "slotMagQ " + bs).split(
            "\n")]
        body[-1] += " := by"
        body += ["  decide +kernel"]
        files.append(write(root, "HC_" + nm, [EB.NSB + ".All", NSF + ".Wit"], "a part of the claimed bounds", body))
    body = ["/-- **`checkHamClaim`** of the certificate at the witness's claim, through the jet bridge, the",
            "chunked disc pass and the claimed sums in parts. -/",
            "theorem lg00_hamClaim : checkHamClaim lg00Cert lg00RW.base.R = true :=",
            "  checkHamClaim_of_jet lg00Ham_jet (by",
            "    rw [lg00SlpBalls]",
            "    exact hamClaimOk_of_parts lg00HC_d1sum lg00HC_d2rows (fun a ha => by",
            "      rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl",
            "      exacts [lg00HC_d3row0, lg00HC_d3row1, lg00HC_d3row2, lg00HC_d3row3]) lg00HC_d2sum)"]
    files.append(write(root, "HamClaim", [NSF + ".HC_" + j[0] for j in jobs] + [
        LL.mod("Pilot.JetBridge"), LL.mod("Kernel.Bridges")], "checkHamClaim", body))
    # ---- static, embedding
    files.append(write(root, "Static", base, "checkStatic",
                       ["theorem lg00_checkStatic : checkStatic lg00Cert = true := by", "  decide +kernel"]))
    files.append(write(root, "Embedding", base, "checkEmbedding",
                       ["theorem lg00_checkEmbedding : checkEmbedding lg00Cert = true := by", "  decide +kernel"]))
    # ---- invariance and energy through the cfgFull chain
    full_c = home_of(root, "Full", r"theorem lg00SegsAllFull")
    full_p = home_of(root, "Full", r"theorem lg00PlanFull :")
    full_w = home_of(root, "Full", r"theorem lg00WantEFull")
    ms = ("((d1Slots 2 lg00Jet).map fun i =>\n      (lg00CkptFull.slotPair lg00Cert.weight i).1)")
    for a in range(4):
        body = ["theorem lg00_invRow%d : ble ((invarianceModel 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s" % a,
                "    lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc %s %d).supBound" % (ms, a),
                "      lg00Cert.weight) (ofRatDown lg00Cert.params.err) = true := by", "  decide +kernel"]
        files.append(write(root, "InvRow%d" % a, base + [LL.mod("Full.Ckpt"), LL.mod("Jet")],
                           "invariance row %d" % a, body))
    body = ["theorem lg00_energyRes : energyOk 2 lg00Cert.weight lg00Cert.piEnc",
            "    (lg00CkptFull.slotPair lg00Cert.weight lg00Jet.v0).1 lg00Cert.params.E0",
            "    lg00Cert.params.err = true := by",
            "  decide +kernel"]
    files.append(write(root, "EnergyRes", base + [LL.mod("Full.Ckpt"), LL.mod("Jet")], "the energy", body))
    body = ["theorem lg00_checkInvariance : checkInvariance lg00Cert = true :=",
            "  checkInvariance_of_ckpt lg00Ham_jet lg00CkptFull lg00PlanFull lg00SegsAllFull lg00WantFull",
            "    (forall_lt_four lg00_invRow0 lg00_invRow1 lg00_invRow2 lg00_invRow3)",
            "",
            "theorem lg00_checkEnergy : checkEnergy lg00Cert = true :=",
            "  checkEnergy_of_ckpt lg00Ham_jet lg00CkptFull lg00PlanFull lg00SegsAllFull lg00WantEFull",
            "    lg00_energyRes"]
    files.append(write(root, "Invariance", sorted({full_c, full_p, full_w}) + [
        NSF + ".InvRow%d" % a for a in range(4)] + [NSF + ".EnergyRes", LL.mod("Pilot.JetBridge"),
                                                    LL.mod("Kernel.StageTwo"),
                                                    "KAM.CertificateSharp.Kernel.SegBridges"],
        "checkInvariance and checkEnergy", body))
    # ---- torsion
    low_c = home_of(root, "Low", r"theorem lg00ComposeLow")
    gram = home_of(root, "Gram", r"theorem lg00GramCheck")
    stages = sorted({home_of(root, "Torsion", r"theorem lg00TStage_%d :" % s) for s in range(10)})
    W_, CFG, PE = "lg00Cert.weight", "lg00Cert.cfgLow", "lg00Cert.piEnc"
    body = [
        "theorem lg00TEps_eq : gramInvRadius lg00GramDB = some lg00TEps := by", "  decide +kernel", "",
        "theorem lg00TMs_eq :",
        "    (torsionSlots 2 lg00Jet).map (fun i => (lg00CkptLow.slotPair lg00Cert.weight i).1) = lg00TMs :=",
        "  eq_of_modelsBeq (by decide +kernel)", "",
        "/-- The torsion matrix of the certificate (the stages `[4,8]`, `[4,9]` and the frequency column). -/",
        "noncomputable def lg00TT : ModelMatrix LGF :=",
        "  buildMat (2 + 1) (2 + 1) fun i j =>",
        "    if i < 2 then (if j < 2 then modelMatrixEntry lg00TS8 i j",
        "      else freqModel 2 lg00Cert.freqBox lg00Cert.params.s i)",
        "    else (if j < 2 then modelMatrixEntry lg00TS9 0 j else zeroModel)", "",
        "theorem lg00TorsionModels :",
        "    torsionModels 2 lg00Cert.ham lg00Cert.emb lg00Cert.wit lg00Cert.gramInv lg00GramDB lg00Cert.freqBox",
        "      lg00Cert.params.s %s %s %s = some lg00TT :=" % (W_, CFG, PE),
        "  torsionModels_eq_of_stages 2 lg00Cert.ham lg00Cert.emb lg00Cert.wit lg00Cert.gramInv lg00GramDB",
        "    lg00Cert.freqBox lg00Cert.params.s %s %s %s lg00TEps_eq" % (W_, CFG, PE),
        "    (by rw [show lg00Cert.ham.jet = lg00Jet from lg00Ham_jet, lg00ComposeLow, lg00TMs_eq])",
        "    rfl rfl rfl lg00TStage_0 lg00TStage_1 lg00TStage_2 lg00TStage_3 lg00TStage_4 lg00TStage_5",
        "    lg00TStage_6 lg00TStage_7 lg00TStage_8 lg00TStage_9", "",
        "theorem lg00_checkTorsion : checkTorsion lg00Cert = true :=",
        "  (checkTorsion_eq_of lg00GramCheck lg00TorsionModels).trans (by decide +kernel)"]
    files.append(write(root, "Torsion", [low_c, gram] + stages + base + [LL.mod("Pilot.JetBridge"),
                                                                           LL.mod("Kernel.StageTwo"),
                                                                           "KAM.CertificateSharp.Kernel.Stage"],
                       "the torsion", body))
    # ---- frames
    files.append(write(root, "FrameL", [NSF + ".Wit"], "the frame bound of L", [
        "theorem lg00_frameL : checkFrameL lg00Cert lg00RW.base.R.bL = true := by", "  decide +kernel"]))
    files.append(write(root, "FrameN", [NSF + ".Torsion", NSF + ".Wit"], "the frame bounds of N", [
        "theorem lg00_frameN : checkFrameN lg00Cert lg00RW.base.R.bN lg00RW.base.R.bNt = true :=",
        "  (checkFrameN_eq_of lg00GramCheck lg00TEps_eq (frameNModels_eq_of_stage 2 lg00Cert.emb",
        "    lg00Cert.gramInv lg00TEps %s %s %s rfl rfl lg00TStage_0)).trans (by decide +kernel)" % (W_, CFG, PE)]))
    files.append(write(root, "FrameT", [NSF + ".Torsion", NSF + ".Wit"], "the frame bound of T", [
        "theorem lg00_frameT : checkFrameT lg00Cert lg00RW.base.R.bT = true :=",
        "  (checkFrameT_eq_of lg00GramCheck lg00TorsionModels).trans (by decide +kernel)"]))
    files.append(write(root, "Frames", [NSF + ".FrameL", NSF + ".FrameN", NSF + ".FrameT"], "the frame majorants", [
        "theorem lg00_frameOm : checkFrameOmega lg00Cert (freqNormUp lg00Cert.freqBox) = true := by",
        "  decide +kernel", "",
        "theorem lg00_frames : checkFrameMajorants lg00Cert (lg00RW.base.R.frame lg00Cert.freqBox) = true := by",
        "  show (checkFrameL lg00Cert lg00RW.base.R.bL && checkFrameN lg00Cert lg00RW.base.R.bN lg00RW.base.R.bNt &&",
        "    checkFrameT lg00Cert lg00RW.base.R.bT && checkFrameOmega lg00Cert (freqNormUp lg00Cert.freqBox)) = true",
        "  rw [lg00_frameL, lg00_frameN, lg00_frameT, lg00_frameOm]",
        "  rfl"]))
    # ---- the check
    body = [
        "/-- **The v2 certifier passes on `lg00Cert`** at route A refined with the certified sharp sites",
        "(`routeV2AllS`, witness `lg00RW`). -/",
        "theorem lg00_check : checkTorusCertificateV2 routeV2AllS lg00Cert (Sum.inr lg00RW) = true := by",
        "  rw [checkTorusCertificateV2_routeV2AllS_aS]",
        "  show ((checkStatic lg00Cert && checkHamBounds lg00Cert && checkEmbedding lg00Cert &&",
        "    checkInvariance lg00Cert && checkEnergy lg00Cert && checkGram lg00Cert && checkTorsion lg00Cert) &&",
        "    (checkHamClaim lg00Cert lg00RW.base.R && checkFrameMajorants lg00Cert (lg00RW.base.R.frame lg00Cert.freqBox) &&",
        "      refinedCoreS 2 lg00Cert.params lg00Cert.freqBox lg00RW)) = true",
        "  rw [lg00_checkStatic, lg00_hamBounds, lg00_checkEmbedding, lg00_checkInvariance, lg00_checkEnergy,",
        "    lg00_checkGram, lg00_checkTorsion, lg00_hamClaim, lg00_frames, lg00_refinedCore]",
        "  rfl"]
    files.append(write(root, "Check", [NSF + m for m in (".Static", ".Embedding", ".Invariance", ".Torsion",
                                                        ".HamClaim", ".Frames", ".RefinedCore")] + [
        EB.NSB + ".HamBounds"], "the v2 check", body))
    return files, w


if __name__ == "__main__":
    STATE = sys.argv[1]
    S = pickle.load(open(STATE, "rb"))
    root = sys.argv[2] if len(sys.argv) > 2 else LL.PKG
    files, w = emit(S, root)
    print("%d files; X* = %.4g" % (len(files), float(w["Xs"])))
