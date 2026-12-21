/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replace.Head
public import SJSUFull.Replace.Resume
public import SJSUFull.Kepler.NoCrossing
import Mathlib.Tactic.NormNum

/-!
Physical and Kepler consequences of any two matching families of blocks.
The two directions may use completely different proposals.
-/

public section
noncomputable section
namespace SJSUReplace.Both
open SJSUReplay SJSUReplay.Method
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge

variable {x y : Nat → Vertex} {n : Nat}
variable (h : Both x y n) (hp : 0 < n) (hn : n ≤ 400)
include h hp hn

theorem exactOrbit : Result (2500*n) (fromPhysical l ν c center) := by
  obtain ⟨_,_,a⟩ := h.accepted hp
  exact a.exactOrbit hp hn

theorem physical_bound {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) : Result (2500*n) z := by
  obtain ⟨_,_,a⟩ := h.accepted hp
  exact a.physical_bound hp hn hx

theorem canonical_bound {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ 7/10^24) :
    Result (2500*n) z := by
  obtain ⟨_,_,a⟩ := h.accepted hp
  exact a.canonical_bound hp hn hx

theorem joint {z : Canonical.Phase 2} (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :
    SJSULP.Joint z (l*(-(2500*n))) (l*(2500*n)) :=
  SJSULP.joint (h.physical_bound hp hn hx)

theorem noCrossing {z : Canonical.Phase 2} (hx : SJSULP.Cube z (7/10^24)) :
    SJSULP.NoCrossing z (l*(2500*n)) :=
  SJSULP.noCrossing (h.canonical_bound hp hn (hx.bound (by norm_num))) (by rw [mul_neg]) le_rfl

omit h hp hn in
theorem million (all : Both x y 400) : FullMillion (fromPhysical l ν c center) := by
  obtain ⟨_,_,a⟩ := all.accepted (by decide)
  exact a.million

end SJSUReplace.Both
end
