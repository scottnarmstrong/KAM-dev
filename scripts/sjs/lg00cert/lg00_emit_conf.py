#!/usr/bin/env python3
"""LG00-T2: emit the confinement checks of LG00-CONF revision 4 (section 4R of LG00-CONFINEMENT.md) (untrusted tooling).

  box                 LG00/Box/Data.lean: `lg00Box : BoxData` (the action box [alpha, beta], the derivative bounds m, M,
                      the strip weight and the polydisc over the box of `checkBoxDeriv`'s disc pass)
  torus TORUS.pkl     LG00/<TREE>/Final/Conf.lean (env LG00_TREE = TP or TPP): `lg00ConfData : TorusCheckData` and the
                      checks checkEnergyLevel, checkAngleGraphReal, checkActRow, checkAngleSup, checkSepLower (TP) /
                      checkSepUpper (TPP), checkTR2Lower / checkTR2Upper, checkTorusRange, one declaration each
  common              LG00/ConfCommon.lean: `checkBoxDeriv` of T' (from the box disc pass LG00/Box/All.lean and the jet
                      bridge) and `checkConfCommon` of the two certificates
The data: lam, Lam, Ubar from the Lean formulas on the kept modes (lg00_conf_facts.py), rounded up with slack 1.001 at
6 significant digits; the separation bound a1(theta0) -/+ 1e-6 rounded outward at 1e-6.  The box constants are below.
Usage: python3 -I lg00_emit_conf.py box | torus TORUS.pkl | common
"""
import os, sys, math
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "lg00"))
import lg00_lean as LL          # noqa: E402

# the box (lg00_boxballs.py on exactly this box: m = 26.7581, M = 27.2159; cone ratio 1.42 at the L = 18 radii)
BOX_LO = (F(-107, 10000), F(-571, 10000))
BOX_HI = (F(207, 10000), F(571, 10000))
BOX_M_LO, BOX_M_HI = F(2675, 100), F(2722, 100)
BOX_RHO = F(1, 10 ** 6)
PAD = F(1, 10 ** 6)
CONF_OPENS = ("KAM", "KAM.Certificate", "KAM.Application", "LG00.Confinement")


def up(x, digits=6):
    """x rounded up to `digits` significant digits (a short rational)."""
    x = F(x)
    if x == 0:
        return x
    e = math.floor(math.log10(abs(float(x)))) - digits + 1
    q = F(10) ** e
    return -((-x) // q) * q if x > 0 else -((-x) // q) * q


def at(x, step, upward):
    x, step = F(x), F(step)
    return (-((-x) // step) if upward else x // step) * step


def lit(q):
    s = LL.rat_short(F(q))
    if s is None:
        return "(%d / %d : ℚ)" % (F(q).numerator, F(q).denominator)
    return s if s.startswith("(") else "(%s : ℚ)" % s


def box_module():
    import lg00_gen as G
    w = G.weight_for(BOX_RHO, G.EXP_HALV, G.EXP_ORDER)
    centre = [(BOX_LO[j] + BOX_HI[j]) / 2 for j in range(2)]
    radius = [(BOX_HI[j] - BOX_LO[j]) / 2 + PAD for j in range(2)]
    body = ["/-- **The action box** `B = [α, β]` of the confinement, its derivative bounds `m`, `M` (CF2, CF3),",
            "and the polydisc of `checkBoxDeriv`'s disc pass (strip `ρ = 10⁻⁶`, the box plus `10⁻⁶`). -/",
            "def lg00Box : BoxData where",
            "  boxLo := ![%s, %s]" % (lit(BOX_LO[0]), lit(BOX_LO[1])),
            "  boxHi := ![%s, %s]" % (lit(BOX_HI[0]), lit(BOX_HI[1])),
            "  m := %s" % lit(BOX_M_LO),
            "  M := %s" % lit(BOX_M_HI)]
    body += LL.wrap("weight := ⟨%s, %s⟩" % (lit(BOX_RHO), lit(w)), indent="  ")
    body += LL.wrap("centre := [%s]" % ", ".join(lit(x) for x in centre), indent="  ")
    body += LL.wrap("radius := [%s]" % ", ".join(lit(x) for x in radius), indent="  ")
    text = LL.module(["LG00.Confinement.Check.Box"], "# LG00 confinement: the action box (generated)\n\n"
                     "`scripts/sjs/lg00cert/lg00_emit_conf.py box`.", body, ns="LG00.Box", opens=CONF_OPENS)
    return LL.write(LL.PKG, "LG00.Box.Data", text)


def torus_module(pkl):
    import lg00_conf_facts as CF
    os.environ.setdefault("LG00_L", "18")
    ch = CF.chart()
    ip = CF.initial_point(ch)
    t = CF.torus_facts(pkl, ch, ip["t0"])
    lower = LL.TREE == "TP"
    lam, Lam, Ubar = up(t["lam"] * 1.001), up(t["Lam"] * 1.001), up(t["Ubar"] * 1.001)
    bound = at(t["a1_t0"] + 1e-6, F(1, 10 ** 6), True) if lower else at(t["a1_t0"] - 1e-6, F(1, 10 ** 6), False)
    disp, rinf = F(1, 10 ** 10), F(29, 5000000)
    err = (Lam + disp / rinf) * (Ubar + disp) + disp
    a0 = F(ip["a0"][0])
    margin = (a0 - (bound + err)) if lower else (bound - err - a0)
    print("%s: lam %s Lam %s Ubar %s bound %s; TR2 margin %.6f (float a0)" % (
        LL.TREE, float(lam), float(Lam), float(Ubar), float(bound), float(margin)))
    assert margin > F(1, 10000), "TR2 margin too small"
    sep, tr2 = ("checkSepLower", "checkTR2Lower") if lower else ("checkSepUpper", "checkTR2Upper")
    body = ["/-- The confinement data of this torus (LG00-CONF revision 4): `λ`, `Λ`, `Ū` and the bound of `a₁` at",
            "the initial angle (%s). -/" % ("`Â`, lower torus" if lower else "`Ǎ`, upper torus"),
            "def lg00ConfData : TorusCheckData where",
            "  lam := %s" % lit(lam), "  Lam := %s" % lit(Lam), "  Ubar := %s" % lit(Ubar),
            "  bound := %s" % lit(bound), ""]
    checks = [("checkEnergyLevel", "checkEnergyLevel lg00Cert"),
              ("checkAngleGraphReal", "checkAngleGraphReal lg00Cert lg00ConfData.lam"),
              ("checkActRow", "checkActRow lg00Cert lg00ConfData.Lam"),
              ("checkAngleSup", "checkAngleSup lg00Cert lg00ConfData.Ubar"),
              ("checkSep", "%s lg00Cert lg00RhoData lg00ConfData.bound" % sep),
              ("checkTR2", "%s lg00Cert lg00ConfData" % tr2)]
    for nm, st in checks:
        body += ["theorem lg00_%s : %s = true := by" % (nm, st), "  decide +kernel", ""]
    body += ["theorem lg00_checkTorusRange : checkTorusRange lg00Cert lg00ConfData.actRange = true := rfl"]
    text = LL.module([LL.mod("Data.Cert"), "LG00.Confinement.Check.Assemble", "LG00.Confinement.Check.InitData",
                      "KAM.Application.GraphCheck"],
                     "# LG00 confinement: the checks of this torus (generated)\n\n"
                     "`scripts/sjs/lg00cert/lg00_emit_conf.py torus` (LG00-CONF revision 4, section 4R).", body,
                     opens=CONF_OPENS)
    return LL.write(LL.PKG, LL.mod("Final.Conf"), text)


def common_module():
    body = ["/-- **CF2, CF3**: the disc pass of the jet on the box polydisc, through the jet bridge. -/",
            "theorem lg00_checkBoxDeriv : checkBoxDeriv LG00.TP.lg00Cert lg00Box = true :=",
            "  checkBoxDeriv_of_balls (by",
            "      show lg00Ham.jet.prog.balls 2 lg00Box.weight lg00Box.centre lg00Box.radius 30 = _",
            "      rw [lg00Ham_jet]",
            "      exact lg00BoxSlpBalls)",
            "    (by decide +kernel) (by decide +kernel)", "",
            "/-- **CF1, RB1–RB4** of the two certificates and the box. -/",
            "theorem lg00_checkConfCommon :",
            "    checkConfCommon LG00.TP.lg00Cert LG00.TPP.lg00Cert LG00.TP.lg00ConfData",
            "      LG00.TPP.lg00ConfData lg00Box = true := by",
            "  decide +kernel"]
    text = LL.module(["LG00.TP.Final.Conf", "LG00.TPP.Final.Conf", "LG00.Box.Balls.All", "LG00.JetBridge"],
                     "# LG00 confinement: the common checks (generated)\n\n"
                     "`scripts/sjs/lg00cert/lg00_emit_conf.py common`.", body, ns="LG00.Box", opens=CONF_OPENS)
    return LL.write(LL.PKG, "LG00.ConfCommon", text)


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "box":
        print(box_module())
    elif cmd == "torus":
        print(torus_module(sys.argv[2]))
    elif cmd == "common":
        print(common_module())
