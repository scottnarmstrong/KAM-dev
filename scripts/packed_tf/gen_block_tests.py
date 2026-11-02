#!/usr/bin/env python3
"""HD-LAYER: generate `KAM/CertificateSharp/PackedTF/BlockTests.lean`, the cheap default-build kernel tests of the
Taylor x Fourier blocks on toy nodes (PREVIEW-PACKEDTF-1, P2). Each block gets one positive case (its exact output from
the bit-exact mirror, `= true`) and one negative case one ulp off (`= false`). Toy book: the box |k_0| <= 2,
|k_1| <= 1 (5 x 3 slots), scale 2^32, `CertFixed 32`. Deterministic. Usage: python3 -I gen_block_tests.py OUT.lean.
Apache-2.0."""
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tfmirror as TM  # noqa: E402

JG = TM.JG
JG.pc_mul = TM.pc_mul
P, Q, K0, K1, WP, LB = 32, 8, 2, 1, 128, 34
W, RHO = F(1007, 1000), F(1, 1000)
C = TM.Ctx(W, WP, K0, K1, P, Q)
B = C.B
st = dict(lb=LB, aW=0, aB=0, smax=P)
bk0 = JG.Book(lb=LB, aW=2 ** 100, aB=2 ** 100, smax=P, ls=100, lsb=100, off=C.off, w=WP, P=P, q=Q)


def node(seed, r, zero_mode=None):
    """A deterministic toy node: coefficients below 2^31 in absolute value (|c| < 1/2 at scale 2^32)."""
    dre, dim = {}, {}
    x = seed
    for k0 in range(-K0, K0 + 1):
        for k1 in range(-K1, K1 + 1):
            x = (x * 1103515245 + 12345) % (2 ** 31)
            dre[(k0, k1)] = (x % (2 ** 29)) - 2 ** 28
            x = (x * 1103515245 + 12345) % (2 ** 31)
            dim[(k0, k1)] = (x % (2 ** 27)) - 2 ** 26
    if zero_mode is not None:
        dre = {(0, 0): zero_mode}
        dim = {}
    xx = (JG.pack(C.Lb, dre), JG.pack(C.Lb, dim))
    return JG.Node(False, 2 ** LB, P, xx, r, C.pnorm(C.Lb, P, xx))


a0, a1, b0, b1 = node(1, 2 ** 10), node(2, 2 ** 11), node(3, 2 ** 9), node(4, 2 ** 12)
coef = TM.tf_coef(C, bk0, [(a0, b1), (a1, b0)], st)
addn = TM.tf_add(C, bk0, a0, b0, st)
affn = TM.tf_affz(C, bk0, 2 ** 31, True, a0, st)
scln = TM.tf_scalez(C, bk0, 3 * 2 ** 30, a0, st)
cand = JG.Node(False, 2 ** LB, P, a1.x, 0, C.pnorm(C.Lb, P, a1.x))
radA, radB = 2 ** 8, 2 ** 9
rad = TM.tf_rad(C, 2, [(1, 1)], [a0, a1], [b0, b1], radA, radB)
# inv, M = 1: f = 3/2, the candidate y = round(2/3 2^32) / 2^32, the residual 1 - f y (product, then 1 - .)
f15 = node(0, 2 ** 6, zero_mode=3 * 2 ** 31)
ycand = node(0, 0, zero_mode=round(F(2, 3) * 2 ** 32))
ycand = JG.Node(False, 2 ** LB, P, ycand.x, 0, ycand.nb)
fy = TM.tf_coef(C, bk0, [(f15, ycand)], st)
e1 = TM.tf_affz(C, bk0, 2 ** P, True, fy, st)
rE = TM.tf_rad(C, 1, [], [f15], [ycand], 0, 0)
inv_out = TM.tf_inv_out(C, [e1], rE, [ycand], F(1, 2))
# sqrt, M = 1 (scalar check): nodes with chosen bounds
sA = JG.Node(False, 2 ** LB, P, (0, 0), 2 ** 30, 2 ** 31)          # |f - cA| <= 3/4 < cA = 1
sS = JG.Node(False, 2 ** LB, P, (0, 0), 0, 2 ** 30)                # |y - cS| <= 1/4
sE = JG.Node(False, 2 ** LB, P, (0, 0), 2 ** 4, 2 ** 6)            # the residual
sqrt_out = TM.tf_sqrt_out(C, [sA], 0, [sS], 0, [sE], 2 ** 3, 1, F(7, 8), 1, F(1, 2))
# bound, d = 1, M = 2, s = 1/2
bnd = TM.tf_bound(C, [0, 1], [a0, a1], radA, F(1, 2))
eta = F(bnd, 2 ** P)
# the book from the observed loads, at the fixed width
aC = 2 ** 33
fb = TM.book_of(C, st, aC)
assert fb.w <= WP, fb.w
fb.w = WP


def lean_x(z, name, out):
    """A box part as a narrow literal (`jSpread`, JetIngest.lean), chunks of 256 bits (64 hex digits per line)."""
    if z == 0:
        return "0"
    wn, Y, L1, L2 = JG.narrow(C, z)
    body, _ = JG.nat_tree(Y, bits=256)
    out.append("def %s : ℕ :=\n%s\n" % (name, body))
    return "jSpread %d %d %d %d %d %d %d %s" % (C.Lb.dims[0], C.Lb.dims[1], C.Lb.S, C.Lb.w, wn, L1, L2, name)


defs = []


def emit_node(name, nd, r=None, nb=None):
    re_ = lean_x(nd.x[0], name + "_re", defs)
    im_ = lean_x(nd.x[1], name + "_im", defs)
    al = "2 ^ %d" % (nd.A.bit_length() - 1) if nd.A == 2 ** (nd.A.bit_length() - 1) else "%d" % nd.A
    defs.append("def %s : JNode TF32 :=\n  ⟨false, %s, %d,\n    ⟨%s,\n      %s⟩,\n    ⟨%d⟩, ⟨%d⟩⟩\n" % (
        name, al, nd.e, re_, im_, nd.r if r is None else r, nd.nb if nb is None else nb))


for nm, nd in (("a0", a0), ("a1", a1), ("b0", b0), ("b1", b1), ("coefOut", coef), ("addOut", addn),
               ("affOut", affn), ("sclOut", scln), ("f15", f15), ("ycand", ycand), ("e1", e1), ("sA", sA),
               ("sS", sS), ("sE", sE)):
    emit_node(nm, nd)
for nm, nd in (("coefBad", coef), ("addBad", addn), ("affBad", affn), ("sclBad", scln)):
    emit_node(nm, nd, r=nd.r - 1)
candx = lean_x(cand.x[0], "cand_re", defs), lean_x(cand.x[1], "cand_im", defs)
defs.append("def candX : PC := ⟨%s,\n  %s⟩\n" % candx)


def lay(L):
    return "⟨[%d, %d], [%d, %d], [%d, 1], %d, 1⟩" % (L.lo[0], L.lo[1], L.dims[0], L.dims[1], L.S, L.w)


book = ("def jbk : JBook where\n  Lb := %s\n  LU0 := %s\n  Lw := %s\n  q := %d\n  lb := %d\n  lr := %d\n  lrb := %d\n"
        "  ln := %d\n  aW := %d\n  aB := %d\n  smax := %d\n  ls := %d\n  lsb := %d\n  off := %d\n  P := %d\n  aC := %d\n"
        "  lc := %d\n  lrc := %d\n  lnc := %d\n" % (lay(C.Lb), lay(C.LU0), lay(C.Lw), Q, fb.lb, fb.lr, fb.lrb, fb.ln,
                                                  fb.aW, fb.aB, fb.smax, fb.ls, fb.lsb, fb.off, P, fb.aC, fb.lc,
                                                  fb.lrc, fb.lnc))
T = []


def thm(name, doc, stmt):
    T.append("/-- %s -/\ntheorem %s :\n    %s := by\n  decide +kernel\n" % (doc, name, stmt))


BK = "jBookOk 2 gW jbk"
thm("book_ok", "The toy book and weight.", "(%s && checkWeight gW 0 8) = true" % BK)
thm("coef_ok", "`tfCoefOk`: two pair products summed and reduced.",
    "(%s && tfCoefOk 2 gW jbk [(a0, b1), (a1, b0)] coefOut) = true" % BK)
thm("coef_bad", "`tfCoefOk` refuses an export radius one ulp low.",
    "(%s && tfCoefOk 2 gW jbk [(a0, b1), (a1, b0)] coefBad) = false" % BK)
thm("coefB_ok", "`tfCoefOkB` (balanced weight table) decides the same.",
    "(%s && tfCoefOkB 2 gW jbk [(a0, b1), (a1, b0)] coefOut) = true" % BK)
thm("coefB_bad", "`tfCoefOkB` refuses the one-ulp export too.",
    "(%s && tfCoefOkB 2 gW jbk [(a0, b1), (a1, b0)] coefBad) = false" % BK)
thm("add_ok", "`tfAddOk`.", "(%s && tfAddOk 2 gW jbk a0 b0 addOut) = true" % BK)
thm("add_bad", "`tfAddOk`, one ulp low.", "(%s && tfAddOk 2 gW jbk a0 b0 addBad) = false" % BK)
thm("aff_ok", "`tfAffZOk`: `1/2 - a0`.", "(%s && tfAffZOk 2 gW jbk (%d) true a0 affOut) = true" % (BK, 2 ** 31))
thm("aff_bad", "`tfAffZOk`, one ulp low.", "(%s && tfAffZOk 2 gW jbk (%d) true a0 affBad) = false" % (BK, 2 ** 31))
thm("scale_ok", "`tfScaleZOk`: `(3/4) a0`.", "(%s && tfScaleZOk 2 gW jbk (%d) a0 sclOut) = true" % (BK, 3 * 2 ** 30))
thm("scale_bad", "`tfScaleZOk`, one ulp low.",
    "(%s && tfScaleZOk 2 gW jbk (%d) a0 sclBad) = false" % (BK, 3 * 2 ** 30))
thm("pin_ok", "`candPinOk` at the candidate's own packed norm.",
    "(%s && candPinOk gW jbk candX (⟨%d⟩ : TF32)) = true" % (BK, cand.nb))
thm("pin_bad", "`candPinOk` refuses a norm bound one ulp low.",
    "(%s && candPinOk gW jbk candX (⟨%d⟩ : TF32)) = false" % (BK, cand.nb - 1))
RAD = ("partOk 2 ((List.range 2).flatMap (fun k => [[(0, 0)], [(0, 1), (1, 0)]].getD k []) ++\n"
       "      [(1, 1)]) &&\n"
       "      tfRadOk 2 [(1, 1)] [a0, a1] [b0, b1] (⟨%d⟩ : TF32) (⟨%d⟩ : TF32)\n        (⟨%%d⟩ : TF32)" % (radA, radB))
thm("rad_ok", "`tfRadOk` (with the table's `partOk`).", "(%s) = true" % (RAD % rad))
thm("rad_bad", "`tfRadOk`, one ulp low.", "(%s) = false" % (RAD % (rad - 1)))
thm("inv_ok", "`tfInvOk`: `1/f` on the candidate `y ≈ 2/3` for `f = 3/2`.",
    "tfInvOk 1 [e1] (⟨%d⟩ : TF32) [ycand] (1 / 2 : ℚ) (⟨%d⟩ : TF32) = true" % (rE, inv_out))
thm("inv_bad", "`tfInvOk`, one ulp low.",
    "tfInvOk 1 [e1] (⟨%d⟩ : TF32) [ycand] (1 / 2 : ℚ) (⟨%d⟩ : TF32) = false" % (rE, inv_out - 1))
SQ = ("tfSqrtOk 1 [sA] (⟨0⟩ : TF32) [sS] (⟨0⟩ : TF32) [sE] (⟨%d⟩ : TF32) (1 : ℚ) (7 / 8 : ℚ) (1 : ℚ)\n"
      "      (1 / 2 : ℚ) (⟨%%d⟩ : TF32)" % 2 ** 3)
thm("sqrt_ok", "`tfSqrtOk`.", "%s = true" % (SQ % sqrt_out))
thm("sqrt_bad", "`tfSqrtOk`, one ulp low.", "%s = false" % (SQ % (sqrt_out - 1)))
BD = "tfBoundOk 1 2 (fun k => [[0], [1]].getD k []) [a0, a1] (⟨%d⟩ : TF32) (1 / 2 : ℚ)\n      (%s : ℚ)"
thm("bound_ok", "`tfBoundOk` on `D(1/2)` at the computed bound.",
    "%s = true" % (BD % (radA, "%d / %d" % (eta.numerator, eta.denominator))))
thm("bound_bad", "`tfBoundOk` refuses `η` one ulp below the bound.",
    "%s = false" % (BD % (radA, "%d / %d" % (bnd - 1, 2 ** P))))

HEAD = """/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Assembly
public import KAM.CertificateSharp.Packed.JetIngest

/-!
# Kernel tests of the Taylor × Fourier blocks on toy nodes (default build, cheap)

Generated by `scripts/packed_tf/gen_block_tests.py` (deterministic; the outputs come from the
bit-exact mirror `scripts/packed_tf/tfmirror.py`). The toy book is the box `|k₀| ≤ 2`, `|k₁| ≤ 1`
(5 × 3 slots, width 128) at scale `2^32` with `CertFixed 32`. Every block has a positive case
(`= true`) and a negative case one ulp off (`= false`): `tfCoefOk` and its balanced-table twin
`tfCoefOkB`, `tfAddOk`, `tfAffZOk`, `tfScaleZOk`, `candPinOk`, `tfRadOk`, `tfInvOk`, `tfSqrtOk`,
`tfBoundOk`.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF.BlockTests

open KAM KAM.Certificate KAM.CertificateSharp.Packed KAM.CertificateSharp.PackedTF

/-- The test backend. -/
abbrev TF32 : Type := CertFixed 32

/-- The toy weight. -/
def gW : CertWeight := ⟨(1 / 1000 : ℚ), (1007 / 1000 : ℚ)⟩

"""
txt = HEAD + "/-- The toy book. -/\n" + book + "\n" + "\n".join(defs) + "\n" + "\n".join(T)
txt += "\nend KAM.CertificateSharp.PackedTF.BlockTests\n"
lines = txt.split("\n")
assert max(len(x) for x in lines) <= 100, max(len(x) for x in lines)
open(sys.argv[1], "w").write(txt)
print("lines", len(lines), "book w", fb.w, "lb", fb.lb)
