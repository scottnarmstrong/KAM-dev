/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Bridge.EpochResult
public import SJSUFull.Polynomial.HalfYear
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Closed project statements for one quarter-year on either side of the epoch. -/
public section
noncomputable section
namespace SJSUAnalysis.PlanarBridge
open Canonical Orbital PlanarModel PlanarRecords

theorem halfYear {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^22) :
    ProjectResult ν μ z (-(l/4)) (l/4) bands := by
  have hh := transfer scaling (a := -(1/4)) (b := 1/4) (by norm_num) (by norm_num)
    (SJSUPacked.halfYear hx)
  rwa [mul_neg,mul_one_div] at hh

theorem halfYearExact :
    ProjectResult ν μ (fromPhysical l ν c center) (-(l/4)) (l/4) bands := by
  apply halfYear
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem halfYearBox {z : Phase 2} (hx : ‖z-anchor‖ ≤ 6/10^25) :
    ProjectResult ν μ z (-(l/4)) (l/4) bands := by
  apply halfYear
  exact (norm_sub_le_norm_sub_add_norm_sub _ (input l μ ν anchor) _).trans
    ((add_le_add (lipschitz hx) anchor_near).trans (by norm_num))

end SJSUAnalysis.PlanarBridge
end
