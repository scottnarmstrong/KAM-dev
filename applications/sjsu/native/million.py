"""Proof templates for the two committed checkpoint tables. One assumption per block."""
from __future__ import annotations

from engine import need
from render import HEADER


def name(side, lo, hi):
    need(side in ("F", "B") and 0 <= lo < hi <= 400, "million-year range")
    stem = f"Block{side}{lo:03d}" if hi == lo+1 else f"Group{side}{lo:03d}To{hi:03d}"
    return "SJSUNative." + stem


def block(side, index):
    tag = name(side, index, index+1)
    rev = str(side == "B").lower()
    return tag, HEADER + f"""public import SJSUFull.Schedule.Range
public import SJSUFull.Schedule.Input
public meta import SJSUFull.Schedule.Input

/-!
One block of 10,000 quarter-year steps. The compiled evaluation adds
one compiler assumption to this proof and to every result that uses it.
-/

public section
namespace {tag}
open SJSUSchedule SJSUSchedule.Million

private theorem passed : block {rev} {index} = true := by
  native_decide

theorem valid : Range measured {rev} (input {rev}) {index} {index+1} :=
  isolated (k := {index}) passed

#print axioms valid

end {tag}
"""
def join(side, limits):
    need(len(limits) >= 3, "too few children")
    parts = [name(side, i, j) for i, j in zip(limits, limits[1:])]
    lo, hi = limits[0], limits[-1]
    tag = name(side, lo, hi)
    rev = str(side == "B").lower()

    def combine(xs):
        if len(xs) == 1:
            return xs[0] + ".valid"
        i = len(xs)//2
        return "(Range.append\n      " + combine(xs[:i]) + "\n      " + combine(xs[i:]) + ")"

    imports = "".join("import " + dep + "\n" for dep in parts)
    return tag, HEADER + f"""public import SJSUFull.Schedule.Range
public import SJSUFull.Schedule.Input
{imports}
/-! Compose adjacent ranges of checked blocks. -/
public section
namespace {tag}
open SJSUSchedule SJSUSchedule.Million

theorem valid : Range measured {rev} (input {rev}) {lo} {hi} :=
  {combine(parts)}

#print axioms valid

end {tag}
"""


def conclusions(n):
    f, b = [name(side, 0, n) for side in "FB"]
    tag = f"SJSUNative.Through{n*2500}"
    claims = ["completed", "exactOrbit", "physical", "canonical"]
    t = f"(2500*({n} : Nat))"
    proof = HEADER + f"""public import SJSUFull.Schedule.Confinement
import {f}
import {b}

/-!
Join both time directions at the epoch. All compiler assumptions enter
through the individual block results. This file introduces none.
-/

public section
noncomputable section
namespace {tag}
open SJSUSchedule SJSUSchedule.Million SJSUReplay.Method
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge

theorem completed : test {n} = true :=
  assemble (p := measured) (n := {n}) (x := forwardData) (y := backwardData)
    (by decide) (by decide) {f}.valid {b}.valid

theorem exactOrbit : Result {t} (fromPhysical l ν c center) :=
  initialSpan completed

theorem physical {{z : Canonical.Phase 2}}
    (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) : Result {t} z :=
  SJSUSchedule.physical (p := measured) (n := {n}) (x := forwardData)
    (y := backwardData) completed hx

theorem canonical {{z : Canonical.Phase 2}}
    (hx : ‖z-anchor‖ ≤ 7/10^24) : Result {t} z :=
  SJSUSchedule.canonical (p := measured) (n := {n}) (x := forwardData)
    (y := backwardData) completed hx
"""
    if n == 400:
        claims += ["eachBlock", "millionCenter", "physicalCube", "canonicalCube", "separation"]
        proof += """
theorem eachBlock (rev : Bool) (k : Nat) (hk : k < 400) : block rev k = true :=
  iff_blocks.mp completed rev k hk

theorem millionCenter : FullMillion (fromPhysical l ν c center) :=
  SJSUSchedule.Million.exactOrbit completed

theorem physicalCube {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) : FullMillion z :=
  SJSUSchedule.Million.physical completed hx

theorem canonicalCube {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ 7/10^24) :
    FullMillion z :=
  SJSUSchedule.Million.canonical completed hx

theorem separation {z : Canonical.Phase 2} (hz : SJSULP.Cube z (7/10^24)) :
    SJSULP.NoCrossing z (l*1000000) :=
  SJSUSchedule.Million.noCrossing completed hz
"""
    proof += "\n" + "".join("#print axioms " + n + "\n" for n in claims)
    return tag, proof + f"\nend {tag}\nend\n", claims
