/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Double
public import SJSUFull.Tensor.Node
public import SJSUFull.LongQuadratic.Result
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Translate the integer tests on a stored coefficient array into an operator
norm bound and the two endpoint conditions for quadratic transport.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
open SJSUAnalysis SJSUPacked
open SJSUReplay (all12_true sum_eq)
variable {u v : Cell} {z : Mixed} {b : ℕ}

@[expose] def bend (u : Cell) : Quad Phase :=
  form fun i j ↦ readPoint (u i j) 96

theorem same_eq (h : same u v = true) : u = v := by
  funext i j k
  exact of_decide_eq_true (all12_true (all12_true (all12_true h i) j) k)

theorem at_left (h : same u (left z) = true) : bend u = poly z 0 := by
  rw [same_eq h]
  apply congrArg form
  funext i j
  apply Prod.ext
  · funext k a
    change _ = actual (z i j k a) 96 0
    rw [actual_zero]
    rfl
  funext k a
  change _ = actual (SJSUPacked.derivative (z i j k a)) 96 0
  rw [actual_zero]
  rfl

theorem rounded (z : Mixed) (i j : Idx) :
    ‖arc (z i j) 96 (1/4) - readPoint (right z i j) 96‖ ≤ 2/2^96 := by
  rw [Prod.norm_def]
  apply max_le
  · apply config_bound (by positivity)
    intro k a
    exact actual_next (z i j k a) 96
  apply config_bound (by positivity)
  intro k a
  exact actual_next (SJSUPacked.derivative (z i j k a)) 96

theorem at_right (h : near (right z) u = true) (w : Phase) :
    ‖poly z (1/4) w w-bend u w w‖ ≤ 1/10^11*‖w‖^2 := by
  simp only [poly,bend,form_apply,both_sub]
  apply le_trans (both_bound (r := 2/2^96+2^52/2^96) ?_ w w)
  · rw [sq,mul_assoc (144 * _)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_self_nonneg _)
  intro i j
  apply (norm_sub_le_norm_sub_add_norm_sub _ (readPoint (right z i j) 96) _).trans
  refine add_le_add (rounded z i j) (SJSUReplay.Ten.discrepancy _ _ ?_)
  intro k
  exact of_decide_eq_true (all12_true (all12_true (all12_true h i) j) k)

theorem row_bound (u : Cell) (k : Idx) (x y : Phase) :
    |pick (bend u x y) k| ≤ ((totalRow u k:ℝ)/2^96)*‖x‖*‖y‖ := by
  simp only [bend,form_apply,both,pick_combine,read_pick,totalRow,sum_eq,Nat.cast_sum,
    Finset.sum_div,Finset.sum_mul,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_mul,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^96)]
  rw [mul_comm |pick x i|,mul_comm |pick y j|,mul_right_comm _ |pick y j|]
  exact mul_le_mul (mul_le_mul
    (div_le_div_of_nonneg_right (int_bound (le_refl _)) (by positivity))
    (pick_bound _ _) (abs_nonneg _) (by positivity))
    (pick_bound _ _) (abs_nonneg _) (by positivity)

theorem bounded {H : ℝ} (h : limited u b = true) (cap : (b:ℝ)/2^96 ≤ H) :
    Bounded (bend u) H := by
  have hh : 0 ≤ H := le_trans (by positivity) cap
  refine ⟨hh,fun x y ↦ phase_bound (by positivity) ?_⟩
  intro k
  have e : totalRow u k ≤ b := of_decide_eq_true (all12_true h k)
  exact (row_bound u k x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by positivity)).trans cap)
        (norm_nonneg x)) (norm_nonneg y))

end SJSUQuadratic.Tensor
end
