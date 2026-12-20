/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Newton
public import SJSUFull.Analysis.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Euclidean identities and estimates on the Cartesian representation. -/
public section
noncomputable section
namespace SJSUAnalysis.Edge
variable {d : ℕ}

theorem dot_comm (x y : Vec d) : dot x y = dot y x := by
  simp only [dot, mul_comm]

theorem dot_self (x : Vec d) : dot x x = sqLen x := by simp only [dot,sqLen,sq]

theorem dot_add (x y z : Vec d) : dot (x+y) z = dot x z + dot y z := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem dot_sub (x y z : Vec d) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem dot_smul (x y : Vec d) (r : ℝ) : dot (r • x) y = r*dot x y := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem dot_add_right (x y z : Vec d) : dot x (y+z) = dot x y + dot x z := by
  rw [dot_comm,dot_add,dot_comm y,dot_comm z]

theorem dot_sub_right (x y z : Vec d) : dot x (y-z) = dot x y - dot x z := by
  rw [dot_comm,dot_sub,dot_comm y,dot_comm z]

theorem dot_smul_right (x y : Vec d) (r : ℝ) : dot x (r • y) = r*dot x y := by
  rw [dot_comm,dot_smul,dot_comm]

theorem dot_bound (x y : Vec d) : |dot x y| ≤ len x * len y := by
  apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg _) (len_nonneg _))
  rw [sq_abs,mul_pow,len_sq,len_sq]
  exact cauchy x y

theorem len_smul (r : ℝ) (x : Vec d) : len (r • x) = |r| * len x := by
  apply (sq_eq_sq₀ (len_nonneg _) (mul_nonneg (abs_nonneg _) (len_nonneg _))).mp
  rw [mul_pow,sq_abs,len_sq,len_sq,← dot_self, dot_smul, dot_smul_right, dot_self]
  ring

theorem len_neg (x : Vec d) : len (-x) = len x := by simp [len,sqLen]

theorem len_sub (x y : Vec d) : len (x-y) ≤ len x + len y := by
  rw [sub_eq_add_neg]
  exact (triangle _ _).trans_eq (by rw [len_neg])

theorem len_lower (x y : Vec d) : len x - len y ≤ len (x-y) := by
  have ht := triangle (x-y) y
  rw [sub_add_cancel] at ht
  exact sub_le_iff_le_add.mpr ht

theorem len_lower_rev (x y : Vec d) : len y - len x ≤ len (x-y) := by
  have ht := len_lower y x
  rwa [← neg_sub x y,len_neg] at ht

theorem len_distance (x y : Vec d) : |len x - len y| ≤ len (x-y) :=
  abs_sub_le_iff.mpr ⟨len_lower x y,len_lower_rev x y⟩

theorem len_sum {ι : Type*} (s : Finset ι) (x : ι → Vec d) :
    len (∑ i ∈ s, x i) ≤ ∑ i ∈ s, len (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [len,sqLen]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (triangle _ _).trans (add_le_add (le_refl _) ih)

theorem sq_sub (x y : Vec d) (a b : ℝ) :
    sqLen (a • x - b • y) = a^2*sqLen x - 2*a*b*dot x y + b^2*sqLen y := by
  rw [← dot_self, dot_sub,dot_smul,dot_smul, dot_sub_right,dot_sub_right,
    dot_smul_right,dot_smul_right,dot_smul_right,dot_smul_right,dot_self,dot_self,dot_comm y x]
  ring

/-- The order-three Gram determinant is nonnegative. -/
theorem gram (x y z : Vec d) : sqLen x * sqLen y * sqLen z +
    2*dot x y*dot x z*dot y z -
    sqLen x * dot y z^2 - sqLen y * dot x z^2 - sqLen z * dot x y^2 ≥ 0 := by
  have hx := sq_nonneg' x
  rcases hx.eq_or_lt with he|hp
  · have hy := cauchy x y
    have hz := cauchy x z
    rw [← he,zero_mul] at hy hz
    rw [← he,eq_zero_of_pow_eq_zero (le_antisymm hy (sq_nonneg _)),
      eq_zero_of_pow_eq_zero (le_antisymm hz (sq_nonneg _))]
    norm_num
  have hh := cauchy (sqLen x • y - dot x y • x) (sqLen x • z - dot x z • x)
  rw [sq_sub,sq_sub,dot_sub,dot_smul,dot_smul,dot_sub_right,dot_sub_right,
    dot_smul_right,dot_smul_right,dot_smul_right,dot_smul_right,
    dot_self,dot_comm y x,dot_comm z x] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  linarith only [hh]

theorem skew (x y z : Vec d) :
    len (dot y z • x - dot x z • y) ≤ len x * len y * len z := by
  apply le_of_sq_le_sq _
    (mul_nonneg (mul_nonneg (len_nonneg _) (len_nonneg _)) (len_nonneg _))
  rw [len_sq,sq_sub,mul_pow,mul_pow,len_sq,len_sq,len_sq]
  linarith only [gram x y z,mul_nonneg (sq_nonneg' z) (sq_nonneg (dot x y))]

end SJSUAnalysis.Edge
end
