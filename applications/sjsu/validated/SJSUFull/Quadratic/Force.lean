/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Curvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two nonlinear constants for Newtonian SJSU in the plane. -/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis SJSUAnalysis.Edge
variable {κ : ℝ} {c : Fin 3 → ℝ} {q : Configuration 2}

theorem mixed_le {u v x : Vec 2} {a b r : ℝ}
    (hk : κ ∈ Set.Icc (0:ℝ) 40) (hr : 0 < r) (hx : r ≤ len x)
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖Gravity.pair κ x u v‖ ≤ 240/r^4*a*b := by
  have ha := (norm_nonneg _).trans hu
  have h := Gravity.mixed hk hr hx u v
  norm_num only [Nat.cast_ofNat,Nat.reduceMul] at h
  refine h.trans (mul_le_mul ?_ hv (norm_nonneg _) (by positivity))
  exact mul_le_mul_of_nonneg_left hu (by positivity)

variable (reg : Regime 2 κ c 1) (hq : Distances q)
include reg hq

theorem curvature_le : Bounded (curvature κ c q) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro u v
  rw [curvature_apply,hessianTerm]
  refine le_trans (assemble_norm (a := 240/(22/5)^4*‖u‖*‖v‖)
    (b := 240/(11/5)^4*(2*‖u‖)*(2*‖v‖)) reg.mass ?_ ?_) ?_
  · intro i
    exact mixed_le reg.grav (by norm_num)
      ((le_add_of_nonneg_right (by norm_num)).trans (hq.solarBound i))
      (norm_le_pi_norm _ i) (norm_le_pi_norm _ i)
  · intro i k ne
    exact mixed_le reg.grav (by norm_num)
      ((le_add_of_nonneg_right (by norm_num)).trans (hq.pairBound ne))
      (pair_norm _ i k) (pair_norm _ i k)
  · linarith only [mul_nonneg (norm_nonneg u) (norm_nonneg v)]

theorem remainder {u : Configuration 2} (hu : ‖u‖ ≤ 1/100) :
    ‖newton κ c (q+u) - newton κ c q - tangent κ c q u - curvature κ c q u u‖ ≤
      2*‖u‖^3 := by
  rw [newton_def,newton_def,tangent_apply,newtonJac,curvature_apply,hessianTerm,
    assemble_sub,assemble_sub,assemble_sub]
  refine le_trans (assemble_norm (a := 1920/(22/5)^5*‖u‖^3)
    (b := 1920/(11/5)^5*(2*‖u‖)^3) reg.mass ?_ ?_) ?_
  · intro i
    simp only [Pi.sub_apply,Pi.add_apply,Gravity.diagonal]
    exact (Gravity.expansion reg.grav (by norm_num) (hq.solarBound i)
      ((norm_le_pi_norm _ i).trans hu)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 3) (by positivity))
  · intro i k ne
    simp only [Pi.sub_apply,Pi.add_apply,add_sub_add_comm,Gravity.diagonal]
    exact (Gravity.expansion reg.grav (by norm_num) (hq.pairBound ne)
      (pair_small hu _ _)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (pair_norm _ i k) 3) (by positivity))
  · linarith only [show 0 ≤ ‖u‖^3 by positivity]

end SJSUQuadratic
end
