/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Segment
public import SJSUFull.Quadratic.Node
import Mathlib.Tactic.NormNum

/-!
Test the two ends of the interval. The local parameter runs forward
even for the reverse orbit, which negates all velocities at its epoch.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational

structure Link (a b : Node) (p : Local 2) (z : Table) : Prop where
  prior : JoinCheck p a.point b.point (1/2^160) (1/2^96)
  columns : ∀ i j, SJSURational.Meeting (z i j) (a.second i j) (b.second i j) (1/2^54)

theorem Link.sound {a b : Node} {p : Local 2} {z : Table} (h : Link a b p z)
    (κ : ℝ) (c : Fin 3 → ℝ) :
    SJSUQuadratic.Meeting ((polynomial p z).trial κ c) a.chart b.chart
      (2/2^160) (24/2^96) (288/2^54) := by
  refine ⟨?_,?_,?_,by norm_num⟩
  · have hb := h.prior.sound (by norm_num) (by norm_num) κ c
    norm_num [frameUnit] at hb ⊢
    exact hb
  · change lift _ = lift _
    exact congrArg lift (funext fun i ↦ funext fun j ↦ (h.columns i j).initial)
  intro w
  change ‖lift (fun i j ↦ arc (z i j) (1/4)) w w -
    lift (fun i j ↦ readPoint (b.second i j)) w w‖ ≤ _
  rw [lift_apply,lift_apply,collect_sub]
  apply (collect_le (r := 2/2^54) _ w).trans
  · exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  intro i j
  simpa [div_eq_mul_inv] using (h.columns i j).final (by norm_num)

end SJSUQuadratic.Finite
end
