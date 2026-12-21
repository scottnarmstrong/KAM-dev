/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Two quadratic Taylor inequalities imply a local bound on the difference
of the slopes. This argument needs no explicit mixed Hessian calculation.
-/

public section
noncomputable section
namespace SJSUShear
open Set Filter Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E → E} {x y : E} {L J : E →L[ℝ] E} {r : ℝ}

@[expose] def Expansion (A : E → E) (x : E) (L : E →L[ℝ] E) :=
  ∀ u, ‖u‖ ≤ 1/100 → ‖A (x+u)-A x-L u‖ ≤ ‖u‖^2

theorem Expansion.deriv (h : Expansion A x L) : HasFDerivAt A L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0:E)
    (show (0:ℝ) < min (1/100) ε by positivity)] with u hu
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at hu
  apply (h u hu.1.le).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_right hu.2.le (norm_nonneg u)

theorem Expansion.near (h : Expansion A x L) (k : Expansion A y J)
    (hr : 0 < r) (ht : 2*r ≤ 1/100) (hy : ‖y-x‖ ≤ r)
    {u : E} (hu : ‖u‖ ≤ r) : ‖J u - L u‖ ≤ 6*r^2 := by
  have he : ‖y-x+u‖ ≤ 2*r := (norm_add_le _ _).trans (by linarith)
  have f1 := (h _ (he.trans ht)).trans (pow_le_pow_left₀ (norm_nonneg _) he 2)
  have f2 := (h _ (hy.trans (by linarith))).trans (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  have f3 := (k _ (hu.trans (by linarith))).trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  have eq : J u - L u =
      ((A (x+(y-x+u))-A x-L (y-x+u))-(A (x+(y-x))-A x-L (y-x))) -
        (A (y+u)-A y-J u) := by
    rw [show x+(y-x+u) = y+u by abel,show x+(y-x) = y by abel,map_add]
    abel
  rw [eq]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add f1 f2)) f3).trans (by linarith))

theorem Expansion.slope (h : Expansion A x L) (k : Expansion A y J)
    (hr : 0 < r) (ht : 2*r ≤ 1/100) (hy : ‖y-x‖ ≤ r)
    (u : E) : ‖J u - L u‖ ≤ 6*r*‖u‖ := by
  by_cases h0 : u = 0
  · simp [h0]
  have hp := norm_pos_iff.mpr h0
  have hu : ‖(r/‖u‖) • u‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne']
  have hh := h.near k hr ht hy hu
  rw [map_smul,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hh
  field_simp at hh
  linarith

end SJSUShear
end
