/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.PrefixStable
public import SJSUFull.Bridge.FullSJSU
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Physical conclusions for any two checked prefixes from the same epoch.
The method is a parameter. No correctness assumption on its algorithm is needed.
-/

public section
noncomputable section
namespace SJSUReplay.Method
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital

@[expose] def Result (t : ℝ) (z : Canonical.Phase 2) :=
  FourBody ν μ z (l*(-t)) (l*t) bands millionFloors

variable {α : Type} {mth : Method α} {x y : α} {n : Nat}

theorem physical (hpos : 0 < n) (hn : n ≤ 4000000)
    (h : mth.Prefix false n x) (g : mth.Prefix true n y)
    {z : Canonical.Phase 2} (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :
    Result (years n) z := by
  have ht : 0 < years n := by unfold years; positivity
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (weighted_stability hpos hn h g hx))

theorem exactOrbit (hpos : 0 < n) (hn : n ≤ 4000000)
    (h : mth.Prefix false n x) (g : mth.Prefix true n y) :
    Result (years n) (fromPhysical l ν c center) := by
  apply physical hpos hn h g
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem canonical (hpos : 0 < n) (hn : n ≤ 4000000)
    (h : mth.Prefix false n x) (g : mth.Prefix true n y)
    {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ 7/10^24) :
    Result (years n) z :=
  physical hpos hn h g (canonical_box hx)

theorem million (h : mth.run false 4000000 x = true) (g : mth.run true 4000000 y = true) :
    FullMillion (fromPhysical l ν c center) :=
  fullMillionExact (prefixes (prefix_run h) (prefix_run g))

end SJSUReplay.Method
end
