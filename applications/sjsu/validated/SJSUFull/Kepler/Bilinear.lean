/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Elements
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Comparison of the Kepler elements with those defined from the true velocity.
The bilinear part of the eccentricity vector has norm at most one times the
product of the lengths of its three inputs.
-/

public section
noncomputable section
namespace SJSULP
open SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Orbital

@[expose] def pair (q x y : Vec 2) := dot x y • q - dot q y • x

theorem pair_le (q x y : Vec 2) : len (pair q x y) ≤ len q * len x * len y := by
  apply le_of_sq_le_sq _
    (mul_nonneg (mul_nonneg (len_nonneg _) (len_nonneg _)) (len_nonneg _))
  rw [mul_pow,mul_pow,len_sq,len_sq,len_sq,len_sq]
  have e : sqLen (pair q x y) = (sqLen q * sqLen x - dot q x^2)*sqLen y := by
    simp only [pair,sqLen,dot,Fin.sum_univ_two,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (sq_nonneg' y)

theorem ecc_pair (q v : Vec 2) (g : ℝ) :
    eccVec g q v = (1/g) • pair q v v - (1/len q) • q := by
  ext i
  simp only [eccVec,pair,dot_self,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem ecc_change (q b d : Vec 2) {v : Vec 2} {c : ℝ} (hc : 0 ≤ c)
    (hv : v = (1+c) • b + d) :
    eccVec (1+c) q v - eccVec 1 q b =
      c • pair q b b + pair q d b + (1/(1+c)) • pair q v d := by
  rw [ecc_pair,ecc_pair,sub_sub_sub_cancel_right]
  have hg : 0 < 1+c := by linarith
  ext i
  simp only [pair,hv,dot_add,dot_add_right,dot_smul,dot_smul_right,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  field_simp
  ring

theorem energy_change (b d : Vec 2) {v : Vec 2} {c : ℝ} (hc : 0 ≤ c)
    (hv : v = (1+c) • b + d) :
    sqLen v/(1+c)-sqLen b = c*dot b b + dot d b + (1/(1+c))*dot v d := by
  have hg : 0 < 1+c := by linarith
  rw [← dot_self,← dot_self,hv]
  simp only [dot_add,dot_add_right,dot_smul,dot_smul_right]
  field_simp
  ring

end SJSULP
