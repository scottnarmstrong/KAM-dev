/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
Enlarging the eccentricity interval using the vector formula.
This estimate does not divide by the eccentricity.
-/

public section
noncomputable section
namespace SJSUQuadratic.Orbits
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Edge
variable {x q y v : Vec 2} {γ : ℝ}

@[expose] def radial (γ : ℝ) (q v : Vec 2) := sqLen v/γ-1/len q
@[expose] def along (γ : ℝ) (q v : Vec 2) := dot q v/γ

namespace Close
variable (h : Close q v x y) (hg : 39 ≤ γ)
include h hg

theorem speed_div : |sqLen y/γ - sqLen v/γ| ≤ 30*tol/39 := by
  have hp : 0 < γ := lt_of_lt_of_le (by norm_num) hg
  rw [← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div₀ (mul_nonneg (by norm_num) tol_pos.le) h.squared_speed (by norm_num) hg

theorem radial_size : |radial γ x y| ≤ 2 := by
  have hp : 0 < γ := lt_of_lt_of_le (by norm_num) hg
  have hr : 0 < len x := lt_of_lt_of_le (by norm_num) h.xl
  have hv := pow_le_pow_left₀ (len_nonneg _) h.yh 2
  rw [len_sq] at hv
  have hb := div_le_div₀ (show (0:ℝ) ≤ 8^2 by norm_num) hv (by norm_num) hg
  have hc := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) h.xl
  unfold radial
  have he := div_nonneg (sq_nonneg' y) hp.le
  have hf := one_div_nonneg.mpr hr.le
  exact abs_le.mpr (by constructor <;> linarith only [hb,hc,he,hf])

theorem radial_difference : |radial γ x y - radial γ q v| ≤ tol := by
  rw [radial,radial,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (h.speed_div hg) h.radius).trans
    (by linarith only [tol_pos]))

theorem along_size : |along γ x y| ≤ 7 := by
  have hp : 0 < γ := lt_of_lt_of_le (by norm_num) hg
  have ht := (dot_abs x y).trans (mul_le_mul h.xh h.yh (len_nonneg _) (by norm_num))
  rw [along,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [ht,hg]

theorem along_difference : |along γ x y - along γ q v| ≤ 3*tol := by
  have hp : 0 < γ := lt_of_lt_of_le (by norm_num) hg
  rw [along,along,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [h.product,mul_le_mul_of_nonneg_left hg tol_pos.le,tol_pos]

theorem eccentricity : |ecc γ x y - ecc γ q v| ≤ 2/100000 := by
  have ht := tol_pos
  have a : ‖radial γ x y • (x-q)‖ ≤ 2*tol := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h.radial_size hg) h.dx (norm_nonneg _) (by norm_num)
  have b : ‖(radial γ x y-radial γ q v) • q‖ ≤ tol*33 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h.radial_difference hg) ((norm_le_len _).trans h.qh)
      (norm_nonneg _) ht.le
  have c : ‖along γ x y • (y-v)‖ ≤ 7*tol := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h.along_size hg) h.dy (norm_nonneg _) (by norm_num)
  have d : ‖(along γ x y-along γ q v) • v‖ ≤ 3*tol*7 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h.along_difference hg) ((norm_le_len _).trans h.vh)
      (norm_nonneg _) (by positivity)
  have he : eccVec γ x y - eccVec γ q v =
      (radial γ x y • (x-q)+(radial γ x y-radial γ q v) • q) -
      (along γ x y • (y-v)+(along γ x y-along γ q v) • v) := by
    unfold eccVec radial along
    module
  apply (diff_length (eccVec γ x y) (eccVec γ q v)).trans
  rw [he]
  have h₁ := (norm_add_le _ _).trans (add_le_add a b)
  have h₂ := (norm_add_le _ _).trans (add_le_add c d)
  have h₃ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  exact (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num [tol])

end Close
end SJSUQuadratic.Orbits
end
