/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Join
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Quadratic inversion. A nonlinear correction in a controlled linear basis
costs a factor 1/(1-k) on the defect, never on the incoming radius.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis Metric Set
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Quad (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X →L[ℝ] X →L[ℝ] X

structure Bounded (Z : Quad E) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  bound : ∀ u v, ‖Z u v‖ ≤ H * ‖u‖ * ‖v‖

variable {Z : Quad E} {H R : ℝ} {a b : E}

theorem Bounded.diag (h : Bounded Z H) (ha : ‖a‖ ≤ R) :
    ‖Z a a‖ ≤ H*R^2 := by
  have hn := (norm_nonneg _).trans ha
  rw [sq, ← mul_assoc]
  exact (h.bound _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha h.nonneg) ha
    (norm_nonneg _) (mul_nonneg h.nonneg hn))

theorem Bounded.diff (h : Bounded Z H) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖Z a a - Z b b‖ ≤ 2*H*R*‖a-b‖ := by
  have e : Z a a - Z b b = Z a (a-b) + Z (a-b) b := by
    rw [map_sub,map_sub,sub_apply]
    abel
  rw [e]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha h.nonneg)
    (norm_nonneg (a-b))
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg h.nonneg (norm_nonneg (a-b)))
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((h.bound _ _).trans h₁) ((h.bound _ _).trans h₂)).trans ?_
  exact le_of_eq (by ring)

omit [NormedSpace ℝ E] in
theorem contract [CompleteSpace E] {G : E → E} {w : E} {d k : ℝ}
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hk' : k < 1)
    (hm : ∀ x, ‖x - w‖ ≤ d → ‖G x - w‖ ≤ d)
    (hl : ∀ x, ‖x - w‖ ≤ d → ∀ y, ‖y - w‖ ≤ d → ‖G x-G y‖ ≤ k*‖x-y‖) :
    ∃ x, ‖x-w‖ ≤ d ∧ G x = x := by
  have maps : MapsTo G (closedBall w d) (closedBall w d) := by
    intro x hx
    simpa only [mem_closedBall,dist_eq_norm] using hm x (by
      simpa only [mem_closedBall,dist_eq_norm] using hx)
  let c : ℝ≥0 := ⟨k,hk⟩
  have hc : ContractingWith c (maps.restrict G _ _) := by
    refine ⟨show k < 1 from hk', LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (G x) (G y) ≤ k * dist (x : E) (y : E)
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x (by simpa only [mem_closedBall,dist_eq_norm] using x.2)
      y (by simpa only [mem_closedBall,dist_eq_norm] using y.2)
  obtain ⟨x,hx,hfx,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps hc (mem_closedBall_self hd) (edist_ne_top _ _)
  exact ⟨x,by simpa only [mem_closedBall,dist_eq_norm] using hx,hfx⟩

end SJSUQuadratic
end
