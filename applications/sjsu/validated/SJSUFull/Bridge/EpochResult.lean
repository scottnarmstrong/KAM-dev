/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Bridge.PlanarTransfer
public import SJSUFull.Polynomial.EpochElements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! No numerical hypotheses remain in these one-step statements. -/
public section
noncomputable section
namespace SJSUAnalysis.PlanarBridge
open Canonical Orbital PlanarModel PlanarRecords

theorem firstQuarter {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^22) :
    ProjectResult ν μ z 0 (l/4) bands := by
  have hh := transfer scaling (a := 0) (b := 1/4) (by norm_num) (by norm_num)
    (SJSUPacked.Epoch.modelBands hx)
  rwa [mul_zero,mul_one_div] at hh

theorem firstQuarterExact :
    ProjectResult ν μ (fromPhysical l ν c center) 0 (l/4) bands := by
  apply firstQuarter
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem firstQuarterBox {z : Phase 2} (hx : ‖z-anchor‖ ≤ 6/10^25) :
    ProjectResult ν μ z 0 (l/4) bands := by
  apply firstQuarter
  exact (norm_sub_le_norm_sub_add_norm_sub _ (input l μ ν anchor) _).trans
    ((add_le_add (lipschitz hx) anchor_near).trans (by norm_num))

end SJSUAnalysis.PlanarBridge
end
