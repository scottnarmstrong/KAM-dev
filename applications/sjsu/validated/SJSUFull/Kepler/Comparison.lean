/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common error bound for reciprocal axis and eccentricity divided by radius. -/

public section
noncomputable section
namespace SJSULP
open SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Orbital

@[expose] def error (c B D V : ℝ) := c*(B*B) + D*B + V*D

variable {b v d : Vec 2} {c B D V : ℝ}

structure Shift (c B D V : ℝ) (b v d : Vec 2) : Prop where
  mass : 0 ≤ c
  relation : v = (1+c) • b + d
  bary : len b ≤ B
  other : len d ≤ D
  total : len v ≤ V

theorem error_mono (h : Shift c B D V b v d) :
    error c (len b) (len d) (len v) ≤ error c B D V := by
  have B0 := (len_nonneg _).trans h.bary
  have D0 := (len_nonneg _).trans h.other
  have V0 := (len_nonneg _).trans h.total
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul h.bary h.bary (len_nonneg _) B0) h.mass)
    (mul_le_mul h.other h.bary (len_nonneg _) D0))
    (mul_le_mul h.total h.other (len_nonneg _) V0)

theorem one_le (hc : 0 ≤ c) : |1/(1+c)| ≤ 1 := by
  have hp : 0 < 1+c := by linarith
  rw [abs_of_pos (one_div_pos.mpr hp),div_le_iff₀ hp]
  linarith

theorem scaled {a x y : ℝ} (ha : |a| ≤ 1) (hx : x ≤ y) (h : 0 ≤ x) : |a| * x ≤ y :=
  (mul_le_mul_of_nonneg_right ha h).trans (by simpa)

theorem Shift.axis (h : Shift c B D V b v d) (q : Vec 2) :
    |alpha 1 q b - alpha (1+c) q v| ≤ error c B D V := by
  rw [alpha,alpha,div_one,sub_sub_sub_cancel_left,energy_change b d h.mass h.relation]
  refine le_trans (abs_add_le _ _) (le_trans ?_ (error_mono h))
  refine add_le_add ((abs_add_le _ _).trans ?_) ?_
  · rw [abs_mul,abs_of_nonneg h.mass]
    exact add_le_add (mul_le_mul_of_nonneg_left (dot_bound _ _) h.mass) (dot_bound _ _)
  · rw [abs_mul]
    exact scaled (one_le h.mass) (dot_bound _ _) (abs_nonneg _)

theorem Shift.ecc (h : Shift c B D V b v d) (q : Vec 2) :
    |ecc (1+c) q v - ecc 1 q b| ≤ len q * error c B D V := by
  refine (len_distance _ _).trans ?_
  rw [ecc_change q b d h.mass h.relation]
  apply le_trans _ (mul_le_mul_of_nonneg_left (error_mono h) (len_nonneg q))
  refine (triangle _ _).trans ?_
  have eq : len q * error c (len b) (len d) (len v) =
      c*(len q*len b*len b) + len q*len d*len b + len q*len v*len d := by
    unfold error
    ring
  rw [eq]
  refine add_le_add ((triangle _ _).trans ?_) ?_
  · rw [len_smul,abs_of_nonneg h.mass]
    exact add_le_add (mul_le_mul_of_nonneg_left (pair_le _ _ _) h.mass) (pair_le _ _ _)
  · rw [len_smul]
    exact scaled (one_le h.mass) (pair_le _ _ _) (len_nonneg _)

end SJSULP
