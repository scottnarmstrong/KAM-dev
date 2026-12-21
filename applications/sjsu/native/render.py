"""Lean proof generation. The proof never imports a generator for numerical hints."""
from __future__ import annotations

import re
from engine import need, PURE

HEADER = """/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
"""
# r, trial, orbit implication, exponent of the physical half-width
SETTINGS = {
    10: ("ten", "Ten.trial", "tenRegion", 25),
    100: ("(long Giga.hundred)", "Giga.trial", "hundredRegion", 28),
    1000: ("(long Giga.billion)", "Giga.trial", "billionRegion", 31),
    10000: ("tenGyr", "Giga.trial", "tenGyrRegion", 34),
}


# Keep the optional numerical path inside the same arithmetic library. At the
# joins Lean checks that the literal plan is definitionally equal to Giga.reserve.
RESERVE_RULES = "(long ⟨400000,26000000000⟩)"


def settings(length, reserve, refined=False):
    if refined:
        need(length == 10000 and not reserve, "refined weights require the ten-billion-year plan")
        return "SJSUFeed.Refined.rules", None, "SJSUFeed.Refined.region", 34
    if reserve:
        need(length == 1000, "the second inverse limit is for a billion years only")
        return RESERVE_RULES, "Giga.trial", "reserveRegion", 32
    return SETTINGS[length]


def tick(name, xs):
    def vec(x):
        return "#[\n    " + ",\n    ".join(map(str, x)) + "]"
    need(len(xs) == 156 and all(type(x) is int for x in xs), "checkpoint shape")
    return ("@[expose] def " + name + " : Tick :=\n  ⟨" + vec(xs[:12]) + ",\n   "
            + vec(xs[12:]) + "⟩\n\n")


def label(side, lo, hi):
    need(side in ("F", "B") and 0 <= lo < hi <= 40000000000, "segment label")
    return f"SJSUNative.S{side}{lo}To{hi}"


def header(tag, imports, x, y):
    return HEADER + imports + f"""
/-! Standalone compiled evaluation. Outside the sealed theorem count. -/
public section
namespace {tag}
open SJSUTaylor SJSUReplay SJSUFeed

""" + tick("left", x) + tick("right", y)


def leaf(length, side, lo, hi, x, y, method, *, symmetric=False, reserve=False, batched=False,
         refined=False):
    tag = label(side, lo, hi)
    need(hi <= length * 4000000 and (hi-1)//10000 == lo//10000, "span crosses a block")
    r, trial, _, _ = settings(length, reserve, refined)
    rev = str(side == "B").lower()
    line = f"{rev} {lo} {hi-lo} left right"
    need(method in ("direct", "c"), "proposal method")
    imports = "public import SJSUNative.DirectPath\npublic meta import SJSUNative.DirectPath\n"
    if length == 10000:
        imports += "public import SJSUFull.TenGyr.Rules\npublic meta import SJSUFull.TenGyr.Rules\n"
    if refined:
        need(method == "c" and not symmetric and not batched, "invalid refined method")
        imports += ("public import SJSUFull.Refined.Reader\n"
                    "public meta import SJSUFull.Refined.Reader\n")
    tested = r
    proof = ""
    need(not (symmetric and batched), "select one implementation")
    if symmetric or batched:
        # Keep the exported Segment in the original rules. Only the Boolean changes.
        variant = "Batched" if batched else "Symmetric"
        imports += f"import SJSUFull.{variant}.Equivalence\nmeta import SJSUFull.{variant}.Tests\n"
        name = {10: "ten", 100: "long", 1000: "long", 10000: "tenGyr"}[length]
        tested = r.replace(name, f"SJSUFeed.{variant}." + name)
        proof = f"by\n  rw [← SJSUFeed.{variant}.{name}_eq]\n  exact "
    s = header(tag, imports, x, y)
    if method == "c":
        s += 'private def hint : String := include_str "../proposal.txt"\n\n'
        p = f"{tested}.check {line} hint.toUTF8"
        sound = "Rules.sound"
    else:
        p = f"SJSUCluster.check {tested} {trial} {line}"
        sound = "SJSUCluster.sound"
    s += f"""private theorem passed :
    {p} = true := by
  native_decide

theorem valid : {r}.Segment {rev} {lo} {hi} left right :=
  {proof}{sound} passed

#print axioms valid
end {tag}
"""
    return tag, s


def child(name, reserve):
    if reserve:
        return "(SJSUFeed.asReserve " + name + ".valid (by decide))"
    return name + ".valid"


def append(names, reserve=False):
    if len(names) == 1:
        return child(names[0], reserve)
    i = len(names) // 2
    return ("(Rules.Segment.append\n      " + append(names[:i], reserve) +
            "\n      " + append(names[i:], reserve) + ")")


def node(length, side, limits, x, y, *, reserve=False, refined=False):
    lo, hi = limits[0], limits[-1]
    need(len(limits) >= 3, "a join needs at least two children")
    names = [label(side, i, j) for i, j in zip(limits, limits[1:])]
    tag = label(side, lo, hi)
    r = settings(length, reserve, refined)[0]
    rev = str(side == "B").lower()
    imports = "public import SJSUFull.Feed.Join\n" + "".join("import " + n + "\n" for n in names)
    if length == 10000:
        imports += "public import SJSUFull.TenGyr.Rules\n"
    if refined:
        imports += "public import SJSUFull.Refined.Reader\n"
    if reserve:
        imports += "public import SJSUFull.Reserve.Relax\n"
    s = header(tag, imports, x, y)
    s += f"""theorem valid : {r}.Segment {rev} {lo} {hi} left right :=
  {append(names, reserve)}

#print axioms valid
end {tag}
"""
    return tag, s


def conclusions(length, ticks, *, reserve=False, refined=False):
    need(0 < ticks <= length * 4000000, "length outside the design")
    r, _, result, exponent = settings(length, reserve, refined)
    f, b = [label(side, 0, ticks) for side in "FB"]
    tag = f"SJSUNative.Bound{length}At{ticks}"
    result_module = "SJSUFull.TenGyr.Result" if length == 10000 else "SJSUFull.Feed.Window"
    if refined:
        result_module = "SJSUFull.Refined.Result"
    if reserve:
        result_module = "SJSUFull.Reserve.Result"
        r = "(long Giga.reserve)"
    s = HEADER + f"""public import {result_module}
import Mathlib.Tactic.NormNum
import {f}
import {b}

/-! Conclusions at the checked duration only, in both time directions. -/
public section
noncomputable section
namespace {tag}
open SJSUFeed SJSUReplay
open SJSUAnalysis SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel

theorem checked : Both {r} {ticks} :=
  ⟨_,_,_,_,{child(f, reserve)},{child(b, reserve)}⟩

theorem physical : Region {ticks} (1/10^{exponent}) :=
  {result} checked (by decide)

theorem exactOrbit :
    Method.Result (years {ticks}) (fromPhysical l ν c PlanarModel.center) :=
  physical.exactOrbit (by norm_num)

theorem canonical {{z : Canonical.Phase 2}}
    (hz : ‖z-fromPhysical l ν c PlanarModel.center‖ ≤ (1/10^{exponent})/139) :
    Method.Result (years {ticks}) z :=
  physical.canonical hz

theorem joint :
    SJSULP.Joint (fromPhysical l ν c PlanarModel.center)
      (l*(-years {ticks})) (l*years {ticks}) :=
  physical.joint (by norm_num)

theorem separated {{z : Canonical.Phase 2}}
    (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ 1/10^{exponent}) :
    SJSULP.NoCrossing z (l*years {ticks}) :=
  physical.separated hx
"""
    claims = ["checked", "physical", "exactOrbit", "canonical", "joint", "separated"]
    if length == 10 and ticks == 40000000:
        s += """
theorem restarts : SJSUShift.Family 10000000 4000000 (28/10^26) :=
  SJSUFeed.windows checked
"""
        claims.append("restarts")
    s += "\n" + "".join("#print axioms " + n + "\n" for n in claims)
    return tag, s + f"end {tag}\nend\n", claims


def root_of(m):
    return f"_private.{m}.0.{m}.passed._native.native_decide.ax_1_1"


def check(log, module, leaves, claims=("valid",)):
    need(not re.search(r"(error|warning):", log), "Lean diagnostics " + module)
    rows = re.findall(r"'([\w.]+)' depends on axioms: \[([^]]*)\]", log, re.S)
    need([m for m, _ in rows] == [module + "." + q for q in claims],
         "missing, extra or misordered report " + module)
    expect = {"passed._native.native_decide.ax_1_1"} if leaves == [module] else {
        root_of(m) for m in leaves
    }
    need(len(leaves) == len(expect) > 0, "duplicate or missing dependency")
    for name, row in rows:
        names = [x.strip() for x in row.split(",")]
        actual = set(names)
        need(len(names) == len(actual) and actual == PURE | expect,
             name + " wrong dependencies " + str(sorted(actual ^ (PURE | expect))[:4]))
