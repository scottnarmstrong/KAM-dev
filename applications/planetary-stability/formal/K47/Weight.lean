/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.Columns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# An algebraic check of the force and its derivative

The squared distance S is the exact sum of squares. A positive polynomial
W with small S^3 W^2 - m^2 approximates m/S^(3/2). Each entry of a
candidate tidal tensor is tested after clearing S.
-/
@[expose] public section
noncomputable section
namespace K47.Coeff
open K47.Edge

variable {m w r e y z δ : ℝ}

theorem weight_error (hr : 0 < r) (hm : 0 < m) (hw : 0 ≤ w)
    (test : |(r^2)^3 * w^2 - m^2| ≤ e * m * r^2) :
    |m/r^3-w| * r ≤ e := by
  have eq : |(r^2)^3 * w^2 - m^2| = |m/r^3-w| * r * (r^2 * (m + w*r^3)) := by
    rw [show (r^2)^3 * w^2 - m^2 = -((m/r^3-w)*r*(r^2*(m+w*r^3))) by field_simp; ring,
        abs_neg, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (show 0 < r^2*(m+w*r^3) by positivity)]
  have scale : m*r^2 ≤ r^2 * (m + w*r^3) := by
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (show 0 < m*r^2 by positivity)
  rw [← mul_assoc e]
  exact (mul_le_mul_of_nonneg_left scale (by positivity)).trans (eq ▸ test)

theorem tidal_error (hr : 1/10 ≤ r) (hy : |y| ≤ 4*r^2)
    (hw : |m/r^3-w| * r ≤ e) (test : |r^2*z-y*w| ≤ (δ-40*e)*r^2) :
    |m/r^5*y-z| ≤ δ := by
  have pos : 0 < r := by linarith only [hr]
  have h₁ := (mul_le_mul_of_nonneg_left hr (abs_nonneg (m/r^3-w))).trans hw
  have h₂ : |(m/r^3-w)*y| ≤ 40*e*r^2 := by
    rw [abs_mul]
    exact (mul_le_mul (show |m/r^3-w| ≤ 10*e by linarith only [h₁]) hy
      (abs_nonneg _) ((abs_nonneg _).trans (by linarith only [h₁]))).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos pos)
  have eq : (m/r^5*y-z)*r^2 = (m/r^3-w)*y - (r^2*z-y*w) := by field_simp; ring
  have h₃ := (abs_sub _ _).trans (add_le_add h₂ test)
  rw [← eq, abs_mul, abs_of_nonneg (sq_nonneg r)] at h₃
  exact h₃.trans_eq (by ring)

variable {d : ℕ}

def numerator (x : Vec d) (i j : Fin d) : ℝ :=
  (if i = j then sqLen x else 0) - 3*x i*x j

theorem coord_length (x : Vec d) (i : Fin d) : |x i| ≤ len x := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans (norm_le_len _)

theorem numerator_bound (x : Vec d) (i j : Fin d) : |numerator x i j| ≤ 4*len x^2 := by
  have h : |if i = j then sqLen x else 0| ≤ len x^2 := by
    rw [len_sq]
    split
    · exact (abs_of_nonneg (sq_nonneg' x)).le
    · rw [abs_zero]
      exact sq_nonneg' _
  have g : |3*x i*x j| ≤ 3*len x^2 := by
    rw [mul_assoc,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (coord_length x i) (coord_length x j) (abs_nonneg _) (len_nonneg _)) (by norm_num)
  exact (abs_sub _ _).trans ((add_le_add h g).trans_eq (by ring))

theorem jac_row (m : ℝ) (x v : Vec d) (i : Fin d) :
    jac m x v i = ∑ j, m/len x^5 * numerator x i j * v j := by
  rw [jac,Pi.smul_apply,smul_eq_mul]
  simp only [mul_assoc,← Finset.mul_sum]
  congr 1
  unfold numerator M dot
  simp only [sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true, mul_assoc,← Finset.mul_sum]
  ring

theorem tidal_operator {x v : Vec 3} {J : Fin 3 → Fin 3 → ℝ} (pos : 0 ≤ δ)
    (h : ∀ i j, |m/len x^5 * numerator x i j - J i j| ≤ δ) :
    ‖jac m x v - (fun i ↦ ∑ j, J i j * v j)‖ ≤ 3*δ*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,jac_row]
  simp only [← Finset.sum_sub_distrib,← sub_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : Fin 3, δ*‖v‖)
  · apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul (h i j) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j)
      (abs_nonneg _) pos
  simp [mul_assoc]

end K47.Coeff
end
end
