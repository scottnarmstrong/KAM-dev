/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Third
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound of 96 for the dimensionless third derivative on a line. -/

public section
noncomputable section
namespace SJSUQuadratic.Gravity
open SJSUAnalysis.Edge
variable {d : ℕ}

theorem numerator_bound (x y : Vec d) :
    ‖thirdNumerator x y‖ ≤ 96*len x^4*len y^3 := by
  have hx := len_nonneg x
  have hy := len_nonneg y
  have hd : |dot x y| ≤ len x * len y := by
    apply le_of_sq_le_sq _ (mul_nonneg hx hy)
    rw [sq_abs,mul_pow,len_sq,len_sq]
    exact cauchy x y
  have h₁ : |45*sqLen x*sqLen y-105*dot x y^2| ≤ 60*len x^2*len y^2 := by
    rw [len_sq,len_sq]
    apply abs_le.mpr
    constructor <;> linarith only [cauchy x y,sq_nonneg (dot x y)]
  have h₂ : |45*dot x y^2-9*sqLen x*sqLen y| ≤ 36*len x^2*len y^2 := by
    rw [len_sq,len_sq]
    apply abs_le.mpr
    constructor <;> linarith only [cauchy x y,sq_nonneg (dot x y)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have ha := (norm_le_pi_norm x i).trans (norm_le_len x)
  have hb := (norm_le_pi_norm y i).trans (norm_le_len y)
  rw [Real.norm_eq_abs] at ha hb
  have hu := mul_le_mul hd h₁ (abs_nonneg _) (mul_nonneg hx hy)
  have hv := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (len x))
  rw [Real.norm_eq_abs,thirdNumerator]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, ← len_sq x, ← len_sq y,abs_pow,abs_of_nonneg hx]
  rw [← len_sq x,← len_sq y] at hu hv
  refine (add_le_add (mul_le_mul hu ha (abs_nonneg _) (by positivity))
    (mul_le_mul hv hb (abs_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem planar_len (y : Vec 2) : len y^3 ≤ 3*‖y‖^3 := by
  have hs : len y^2 ≤ 2*‖y‖^2 := by
    rw [len_sq]
    simpa using sq_le_norm y
  have hb : len y ≤ 3/2*‖y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hs,sq_nonneg ‖y‖]
  have h := mul_le_mul hs hb (len_nonneg _) (by positivity)
  linarith only [h]

theorem third_bound {κ r : ℝ} {x : Vec 2} (hk : κ ∈ Set.Icc (0:ℝ) 40)
    (hr : 0 < r) (hx : r ≤ len x) (y : Vec 2) :
    ‖third κ x y‖ ≤ 11520/r^5*‖y‖^3 := by
  have hp := hr.trans_le hx
  have h₀ := hk.1
  rw [third, norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have he := (numerator_bound x y).trans
    (mul_le_mul_of_nonneg_left (planar_len y) (by positivity))
  calc
    _ ≤ 40/len x^9 * (96*len x^4*(3*‖y‖^3)) :=
      mul_le_mul (div_le_div_of_nonneg_right hk.2 (by positivity)) he (norm_nonneg _)
        (by positivity)
    _ = 11520/len x^5*‖y‖^3 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hr.le hx 5)) (by positivity)

end SJSUQuadratic.Gravity
end
