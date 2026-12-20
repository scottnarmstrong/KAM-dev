/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Newton
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Cartesian estimates for one edge, using coordinate sums of squares.
The ambient norm remains the maximum norm throughout.
-/

public section
noncomputable section
namespace SJSUAnalysis.Edge
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ

@[expose] def sqLen (x : Vec d) : ℝ := ∑ a, x a ^ 2
@[expose] def len (x : Vec d) : ℝ := Real.sqrt (sqLen x)
@[expose] def dot (x y : Vec d) : ℝ := ∑ a, x a * y a

theorem sq_nonneg' (x : Vec d) : 0 ≤ sqLen x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem len_nonneg (x : Vec d) : 0 ≤ len x := Real.sqrt_nonneg _
theorem len_sq (x : Vec d) : len x ^ 2 = sqLen x := Real.sq_sqrt (sq_nonneg' x)
theorem cauchy (x y : Vec d) : dot x y ^ 2 ≤ sqLen x * sqLen y :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem norm_le_len (x : Vec d) : ‖x‖ ≤ len x := by
  apply (pi_norm_le_iff_of_nonneg (len_nonneg x)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (len_nonneg x)
  rw [sq_abs, len_sq]
  exact Finset.single_le_sum (f := fun a ↦ x a ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

theorem sq_le_norm (x : Vec d) : sqLen x ≤ (d:ℝ) * ‖x‖ ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin d, ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by simp

theorem len_le_norm (hd : d ≤ 3) (x : Vec d) : len x ≤ 7/4 * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_sq, mul_pow]
  apply (sq_le_norm x).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have : (d:ℝ) ≤ (3:ℕ) := Nat.cast_le.mpr hd
  norm_num only [Nat.cast_ofNat] at this
  linarith only [this]

theorem sq_combination (x y : Vec d) (a b : ℝ) :
    sqLen (fun i ↦ a*x i + b*y i) =
      a^2 * sqLen x + 2*a*b * dot x y + b^2 * sqLen y := by
  simp only [sqLen,dot,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem triangle (x y : Vec d) : len (x+y) ≤ len x + len y := by
  have eq : sqLen (x+y) = sqLen x + 2*dot x y + sqLen y := by
    simpa using! sq_combination x y 1 1
  have h : dot x y ≤ len x * len y := by
    apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg x) (len_nonneg y))
    rw [mul_pow,len_sq,len_sq]
    exact cauchy x y
  apply le_of_sq_le_sq _ (add_nonneg (len_nonneg x) (len_nonneg y))
  rw [len_sq,eq,add_sq,len_sq,len_sq]
  linarith only [h]

theorem sublower (hd : d ≤ 3) (x y : Vec d) : len x - 7/4 * ‖y‖ ≤ len (x+y) := by
  have ht := triangle (x+y) (-y)
  have hn : len (-y) = len y := by simp [len,sqLen]
  rw [add_neg_cancel_right,hn] at ht
  linarith only [ht,len_le_norm hd y]

/-- Numerator of the first directional derivative, with denominator |x|^5. -/
@[expose] def M (x y : Vec d) : Vec d :=
  fun i ↦ (-3*dot x y)*x i + sqLen x*y i

/-- Numerator of the second directional derivative, with denominator |x|^7. -/
@[expose] def T (x y : Vec d) : Vec d :=
  fun i ↦ (15*dot x y^2 - 3*sqLen x*sqLen y)*x i + (-6*sqLen x*dot x y)*y i

theorem first_square (x y : Vec d) : sqLen (M x y) ≤ 4 * (sqLen x)^2 * sqLen y := by
  have h := mul_nonneg (sq_nonneg' x) (sub_nonneg.mpr (cauchy x y))
  unfold M
  rw [sq_combination]
  linarith only [h]

theorem second_square (x y : Vec d) : sqLen (T x y) ≤ 36 * (sqLen x)^3 * (sqLen y)^2 := by
  have hf : 0 ≤ 45*dot x y ^ 2 + 27*sqLen x*sqLen y :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg' _)) (sq_nonneg' _))
  have h := mul_nonneg (mul_nonneg (sq_nonneg' x) (sub_nonneg.mpr (cauchy x y))) hf
  unfold T
  rw [sq_combination]
  linarith only [h]

end SJSUAnalysis.Edge
end
