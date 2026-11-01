#!/usr/bin/env python3
"""LG00-CERT: emit the Hamiltonian (`HamExpr 2`, sqrt form) and its jet literal as Lean modules (untrusted tooling).

  KAM/LG00Cert/Coeffs<i>.lean   the long rationals of the action-angle table (named constants)
  KAM/LG00Cert/Ham.lean         lg00Ham : HamExpr 2   (lg00_chart.Chart.hamexpr, sqrt form)
  KAM/LG00Cert/JetOps<i>.lean   chunks of the jet program (mirror of the landed compiler, adv_jet + lg00_sqrtmirror)
  KAM/LG00Cert/Jet.lean         lg00Jet : HamJet
Usage: python3 -I lg00_emit_jet.py TORUS.pkl [ROOT]
"""
import os, sys, pickle
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts", "sjs", "lg00"))
import lg00_lean as LL          # noqa: E402
import lg00_chart as CH         # noqa: E402
import lg00_sqrtmirror as SQ    # noqa: E402

SQ.install()
import adv_jet                  # noqa: E402

OPS_PER_DEF = 200
DEFS_PER_MOD = 6



def shmod(*a, **k):
    """a shared module (namespace `LG00`): the chart's Hamiltonian and its jet serve both tori."""
    return LL.module(*a, ns=LL.SH, **k)

def chart_of(pkl):
    d = pickle.load(open(pkl, "rb"))
    return CH.Chart(F(d["kappa"]), F(d["ell"]), [F(x) for x in d["s"]], d["K"], form=d.get("form", "taylor"))


def emit(pkl, root):
    ch = chart_of(pkl)
    assert ch.form == "sqrt"
    e = ch.hamexpr()
    J = adv_jet.jet(2, e)
    ops = [tuple(o) if o[0] != "char" else ("char", tuple(o[1])) for o in J["prog"]]
    C = LL.Coeffs("lgC")
    ham_text = LL.hamexpr(e, C)
    op_texts = [LL.slpop(o, C) for o in ops]
    files = []
    # coefficients: split into modules of <= ~700 lines
    body = C.body()
    chunks, cur = [], []
    for line in body:
        cur.append(line)
        if len(cur) > 650 and line == "":
            chunks.append(cur)
            cur = []
    if cur:
        chunks.append(cur)
    cmods = []
    for i, ch_lines in enumerate(chunks):
        name = LL.mod("Coeffs%d" % i)
        cmods.append(name)
        files.append(LL.write(root, name, shmod(
            ["Mathlib.Data.Rat.Defs"] if i == 0 else [cmods[0]],
            "# LG00 coefficients, part %d (generated)\n\nThe long rationals of LG00's action-angle table "
            "(`scripts/sjs/lg00cert/lg00_emit_jet.py`)." % i, ch_lines, opens=())))
    # the Hamiltonian
    hl = ["/-- LG00's secular Hamiltonian (11) in the certificate's chart, sqrt form:",
          "`(κ/ℓ) [A + 2 s₁ s₂ √(1 + x₁) √(1 + x₂) B]` (`lg00_chart.Chart.hamexpr`). -/",
          "def lg00Ham : HamExpr 2 :="] + LL.wrap(ham_text)
    files.append(LL.write(root, LL.mod("Ham"), shmod(
        cmods + ["KAM.Certificate.Expr.Basic"],
        "# The LG00 Hamiltonian (generated)\n\nThe `HamExpr` of the certificate (sqrt form).", hl)))
    # jet ops in chunks
    defs = []
    for i in range(0, len(op_texts), OPS_PER_DEF):
        defs.append(op_texts[i:i + OPS_PER_DEF])
    omods = []
    for m in range(0, len(defs), DEFS_PER_MOD):
        name = LL.mod("JetOps%d" % (m // DEFS_PER_MOD))
        omods.append(name)
        lines = []
        for d in range(m, min(m + DEFS_PER_MOD, len(defs))):
            lines.append("/-- Jet operations %d to %d. -/" % (d * OPS_PER_DEF, d * OPS_PER_DEF + len(defs[d]) - 1))
            lines.append("def lg00Ops%d : List SlpOp := [" % d)
            lines += LL.wrap(", ".join(defs[d]) + "]")
            lines.append("")
        files.append(LL.write(root, name, shmod(
            cmods + ["KAM.Certificate.Expr.Slp"],
            "# LG00 jet program, part %d (generated)" % (m // DEFS_PER_MOD), lines)))
    # right-nested explicitly (`++` is left-associative): lg00Ops0 ++ (lg00Ops1 ++ (... ++ lg00OpsN))
    allops = "lg00Ops%d" % (len(defs) - 1)
    for d in range(len(defs) - 2, -1, -1):
        allops = "lg00Ops%d ++ (%s)" % (d, allops)
    jl = ["/-- The jet of `lg00Ham` (mirror of the landed compiler): %d operations. -/" % len(ops),
          "def lg00Jet : HamJet where",
          "  prog := ⟨" + allops + "⟩" if len(allops) < 80 else "  prog := ⟨"]
    if len(allops) >= 80:
        jl += LL.wrap(allops + "⟩", indent="    ")
    jl += ["  v0 := %d" % J["v0"], "  d1 := %s" % LL.key(J["d1"])]
    jl += ["  d2 :="] + LL.wrap("[" + ", ".join(LL.key(r) for r in J["d2"]) + "]", indent="    ")
    jl += ["  d3 :="] + LL.wrap("[" + ", ".join("[" + ", ".join(LL.key(r) for r in t) + "]" for t in J["d3"])
                                + "]", indent="    ")
    files.append(LL.write(root, LL.mod("Jet"), shmod(
        omods + ["KAM.Certificate.Expr.Slp"],
        "# The LG00 jet literal (generated)\n\nThe compiled jet of `lg00Ham` as a literal "
        "(`HamJet`), for the jet bridge.", jl)))
    print("ham: %d chars, %d named coefficients; jet: %d ops in %d defs, %d modules" % (
        len(ham_text), len(C.order), len(ops), len(defs), len(omods)))
    return files


if __name__ == "__main__":
    root = sys.argv[2] if len(sys.argv) > 2 else LL.PKG
    for f in emit(sys.argv[1], root):
        print(f)
