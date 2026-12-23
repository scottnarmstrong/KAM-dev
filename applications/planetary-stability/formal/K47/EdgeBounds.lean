/-
Copyright (c) 2026. All rights reserved.
Adapted from the SJSU gravitational estimates.
-/
module
public import K47.Geometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! First and second derivative estimates away from a collision. -/

public section
noncomputable section
namespace K47.Edge
variable {d : ℕ}

theorem first_norm (hd : d ≤ 3) (x y : Vec d) :
    ‖M x y‖ ≤ 7/2 * len x ^ 2 * ‖y‖ := by
  apply (norm_le_len _).trans
  apply le_of_sq_le_sq _ (by positivity)
  have h := pow_le_pow_left₀ (len_nonneg y) (len_le_norm hd y) 2
  rw [len_sq] at h
  rw [len_sq, len_sq]
  apply (first_square x y).trans
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * (sqLen x)^2 by positivity)).trans_eq (by ring)

theorem second_norm (x y : Vec d) :
    ‖T x y‖ ≤ 6 * len x ^ 3 * d * ‖y‖^2 := by
  have hx := len_nonneg x
  apply (norm_le_len _).trans
  apply le_of_sq_le_sq _ (by positivity)
  have h := pow_le_pow_left₀ (sq_nonneg' y) (sq_le_norm y) 2
  rw [len_sq]
  apply (second_square x y).trans
  rw [← len_sq x]
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 36 * (len x ^ 2)^3 by positivity)).trans_eq
    (by ring)

@[expose] def jac (κ : ℝ) (x y : Vec d) : Vec d := (κ / len x ^ 5) • M x y
@[expose] def hess (κ : ℝ) (x y : Vec d) : Vec d := (κ / len x ^ 7) • T x y

variable {κ r : ℝ} {x : Vec d}
theorem norm_jac (hd : d ≤ 3) (hk : κ ∈ Set.Icc (0:ℝ) (1/25))
    (hr : 0 < r) (hx : r ≤ len x) (y : Vec d) :
    ‖jac κ x y‖ ≤ (7/50) / r^3 * ‖y‖ := by
  have hp := hr.trans_le hx
  have hk0 := hk.1
  unfold jac
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((1/25) / len x ^ 5) * (7/2 * len x ^ 2 * ‖y‖) :=
      mul_le_mul (div_le_div_of_nonneg_right hk.2 (by positivity)) (first_norm hd x y)
        (norm_nonneg _) (by positivity)
    _ = (7/50) / len x ^ 3 * ‖y‖ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hr.le hx 3)) (norm_nonneg _)

theorem norm_hess (hk : κ ∈ Set.Icc (0:ℝ) (1/25)) (hr : 0 < r) (hx : r ≤ len x)
    (y : Vec d) : ‖hess κ x y‖ ≤ (6/25) * d / r^4 * ‖y‖^2 := by
  have hp := hr.trans_le hx
  have hk0 := hk.1
  unfold hess
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((1/25) / len x ^ 7) * (6 * len x ^ 3 * d * ‖y‖^2) :=
      mul_le_mul (div_le_div_of_nonneg_right hk.2 (by positivity)) (second_norm x y)
        (norm_nonneg _) (by positivity)
    _ = (6/25) * d / len x ^ 4 * ‖y‖^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hr.le hx 4)) (sq_nonneg _)

end K47.Edge
end
end
