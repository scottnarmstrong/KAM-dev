/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
The approximate directional Jacobian can be tested using only a
polynomial identity. Its denominator is the exact sum of squares.
-/
public section
noncomputable section
namespace SJSUAnalysis.Radial
open Set Edge
variable {d : ℕ} {a : Vec d} {κ : ℝ}

theorem exact_jacobian (κ : ℝ) (x u : Vec d) (hx : 4 ≤ sqLen x) :
    sqLen x • jac κ x u = weight κ (sqLen x) • M x u := by
  have hp : 0 < sqLen x := by linarith only [hx]
  have hsp := Real.sqrt_pos.mpr hp
  unfold jac weight len
  rw [smul_smul]
  congr 1
  field_simp
  rw [Real.sq_sqrt hp.le,mul_comm]

theorem gravity_bound (hk : κ ∈ Icc (39:ℝ) 40) (ha : 4 ≤ sqLen a) :
    ‖gravity κ a‖ ≤ 10 := by
  have hp : 0 < sqLen a := by linarith only [ha]
  have hs : 0 < len a := Real.sqrt_pos.mpr hp
  have hk0 : 0 ≤ κ := by linarith only [hk.1]
  change ‖(κ / len a^3) • a‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ κ/len a^3 * len a := mul_le_mul_of_nonneg_left (norm_le_len _) (by positivity)
    _ = κ/sqLen a := by rw [← len_sq]; field_simp
    _ ≤ 10 := (div_le_iff₀ hp).mpr (by linarith only [hk.2,ha])

theorem tangent_bound (hd : d ≤ 3) (hk : κ ∈ Icc (39:ℝ) 40) (ha : 4 ≤ sqLen a)
    (u : Vec d) : ‖jac κ a u‖ ≤ 18*‖u‖ :=
  (norm_jac hd ⟨le_trans (by norm_num) hk.1,hk.2⟩ (by norm_num) (sqrtTwo ha) u).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

/-- The extra contribution when passing from a rounded S to the exact S. -/
theorem restore_exact {s w α b g : ℝ} {x u j : Vec d}
    (hs : |s-sqLen x| ≤ α)
    (hb : ‖j - w • u‖ ≤ b*‖u‖)
    (h : ‖s • j - w • (M x u + (s-sqLen x) • u)‖ ≤ g*‖u‖) :
    ‖sqLen x • j - w • M x u‖ ≤ (g+α*b)*‖u‖ := by
  rw [show sqLen x • j - w • M x u =
    (s • j - w • (M x u + (s-sqLen x) • u)) - (s-sqLen x) • (j - w • u) by module]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,add_mul,mul_assoc]
  exact add_le_add h (mul_le_mul hs hb (norm_nonneg _) ((abs_nonneg _).trans hs))

theorem jacobian_bound {w b e : ℝ} {x u j : Vec d} (hd : d ≤ 3)
    (hs : 4 ≤ sqLen x) (hw : |w - weight κ (sqLen x)| ≤ e)
    (hb : 0 ≤ b) (h : ‖sqLen x • j - w • M x u‖ ≤ b * ‖u‖) :
    ‖jac κ x u - j‖ ≤ (b/4 + 7/2*e)*‖u‖ := by
  have he := (abs_nonneg _).trans hw
  have hsp : 0 < sqLen x := by linarith only [hs]
  rw [norm_sub_rev]
  apply le_of_mul_le_mul_left _ hsp
  rw [← abs_of_pos hsp,← Real.norm_eq_abs, ← norm_smul,smul_sub, exact_jacobian _ _ _ hs]
  rw [show sqLen x • j - weight κ (sqLen x) • M x u =
    (sqLen x • j - w • M x u) + (w - weight κ (sqLen x)) • M x u by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hsp]
  apply (add_le_add h (mul_le_mul hw (first_norm hd x u) (norm_nonneg _) he)).trans
  rw [len_sq]
  have hq := mul_le_mul_of_nonneg_right hs (mul_nonneg hb (norm_nonneg u))
  linarith only [hq]

end SJSUAnalysis.Radial
end
