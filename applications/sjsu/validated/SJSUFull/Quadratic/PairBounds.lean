/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Polarization before the conversion to maximum norms. The Euclidean
parallelogram identity avoids losing a further factor of two.
-/

public section
noncomputable section
namespace SJSUQuadratic.Gravity
open SJSUAnalysis.Edge
variable {d : ℕ} {κ r : ℝ} {x : Vec d}

theorem precise (x y : Vec d) : ‖T x y‖ ≤ 6*len x^3*sqLen y := by
  have hx := len_nonneg x
  have hy := sq_nonneg' y
  apply (norm_le_len _).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_sq]
  apply (second_square x y).trans
  rw [← len_sq x]
  exact le_of_eq (by ring)

theorem diagonal_le (hk : κ ∈ Set.Icc (0:ℝ) 40) (hr : 0 < r) (hx : r ≤ len x)
    (u : Vec d) : ‖pair κ x u u‖ ≤ 120/r^4*sqLen u := by
  have hp := hr.trans_le hx
  have h₀ := hk.1
  have hu := sq_nonneg' u
  rw [diagonal,hess,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1/2*(40/len x^7*(6*len x^3*sqLen u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right hk.2 (by positivity))
        (precise x u) (norm_nonneg _) (by positivity)) (by norm_num)
    _ = 120/len x^4*sqLen u := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hr.le hx 4)) hu

theorem parallelogram (u v : Vec d) :
    sqLen (u+v)+sqLen (u-v) = 2*sqLen u + 2*sqLen v := by
  simp only [sqLen,Pi.add_apply,Pi.sub_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem equal_size (hk : κ ∈ Set.Icc (0:ℝ) 40) (hr : 0 < r) (hx : r ≤ len x)
    (u v : Vec d) (he : ‖u‖ = ‖v‖) : ‖pair κ x u v‖ ≤ 120*d/r^4*‖u‖^2 := by
  have hb := (norm_sub_le _ _).trans
    (add_le_add (diagonal_le hk hr hx (u+v)) (diagonal_le hk hr hx (u-v)))
  rw [← polar,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num),← mul_add,
    parallelogram] at hb
  have hv := sq_le_norm v
  rw [← he] at hv
  have ht := add_le_add (mul_le_mul_of_nonneg_left (sq_le_norm u) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
  have hg := hb.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  exact hg.trans (le_of_eq (by ring))

theorem mixed (hk : κ ∈ Set.Icc (0:ℝ) 40) (hr : 0 < r) (hx : r ≤ len x)
    (u v : Vec d) : ‖pair κ x u v‖ ≤ 120*d/r^4*‖u‖*‖v‖ := by
  by_cases hu : u = 0
  · have hz := left_scale κ x u v 0
    simp only [zero_smul] at hz
    simp only [hu,hz,norm_zero,mul_zero,zero_mul,le_refl]
  by_cases hv : v = 0
  · have hz := right_scale κ x u v 0
    simp only [zero_smul] at hz
    simp only [hv,hz,norm_zero,mul_zero,le_refl]
  have hp := norm_pos_iff.mpr hu
  have hq := norm_pos_iff.mpr hv
  have eq : ‖‖v‖ • u‖ = ‖‖u‖ • v‖ := by
    rw [norm_smul,norm_smul,norm_norm,norm_norm,mul_comm]
  have h := equal_size hk hr hx _ _ eq
  rw [left_scale,right_scale,norm_smul,norm_smul,norm_smul,norm_norm,norm_norm] at h
  apply le_of_mul_le_mul_left _ hq
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

end SJSUQuadratic.Gravity
end
