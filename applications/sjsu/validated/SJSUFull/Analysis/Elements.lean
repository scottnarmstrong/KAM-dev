/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Physical osculating elements using the true relative velocity.
The squared angular momentum is a Gram determinant, in either dimension.
-/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Edge
variable {d : ℕ}

@[expose] def alpha (γ : ℝ) (q v : Vec d) : ℝ := 2/len q - sqLen v/γ
@[expose] def axis (γ : ℝ) (q v : Vec d) : ℝ := 1/alpha γ q v
@[expose] def angularSq (q v : Vec d) := sqLen q * sqLen v - dot q v^2
@[expose] def eccVec (γ : ℝ) (q v : Vec d) :=
  (sqLen v/γ-1/len q) • q - (dot q v/γ) • v
@[expose] def ecc (γ : ℝ) (q v : Vec d) := len (eccVec γ q v)

variable {q v : Vec d} {γ : ℝ}
theorem ecc_nonneg (γ : ℝ) (q v : Vec d) : 0 ≤ ecc γ q v := len_nonneg _

theorem ecc_square (hg : 0 < γ) (hq : 0 < len q) (v : Vec d) :
    ecc γ q v ^ 2 = 1 - angularSq q v * alpha γ q v / γ := by
  rw [ecc,len_sq,eccVec,sq_sub,angularSq,alpha,← len_sq q]
  field_simp
  ring

theorem projection (hg : 0 < γ) (hq : 0 < len q) (v : Vec d) :
    dot (eccVec γ q v) q = angularSq q v / γ - len q := by
  rw [eccVec,dot_sub,dot_smul,dot_smul,dot_self,dot_comm v,angularSq,← len_sq q]
  field_simp
  ring

theorem axis_alpha (ha : 0 < alpha γ q v) : axis γ q v * alpha γ q v = 1 :=
  one_div_mul_cancel ha.ne'

theorem radial (hg : 0 < γ) (hq : 0 < len q)
    (ha : 0 < alpha γ q v) (he : ecc γ q v < 1) :
    axis γ q v * (1-ecc γ q v) ≤ len q ∧ len q ≤ axis γ q v * (1+ecc γ q v) := by
  have hp := dot_bound (eccVec γ q v) q
  rw [projection hg hq] at hp
  have hj : angularSq q v/γ = axis γ q v * (1-ecc γ q v^2) := by
    rw [ecc_square hg hq,axis]
    field_simp
    ring
  rw [hj] at hp
  change |_ - _| ≤ ecc γ q v * len q at hp
  have hb := abs_le.mp hp
  constructor
  · apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg zero_lt_one (ecc_nonneg γ q v))
    linarith only [hb.2]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    linarith only [hb.1]

theorem speed_bound (hg : 0 < γ) (hq : 0 < len q)
    (ha : 0 < alpha γ q v) (he : ecc γ q v < 1) :
    len v ^ 2 ≤ γ*(1+ecc γ q v)/len q := by
  have hr := mul_le_mul_of_nonneg_right (radial hg hq ha he).1 ha.le
  rw [mul_right_comm,axis_alpha ha,one_mul] at hr
  have hv : len q * alpha γ q v = 2 - len q * sqLen v / γ := by
    unfold alpha
    field_simp
  rw [hv] at hr
  have hm := (div_le_iff₀ hg).mp
    (show len q * sqLen v / γ ≤ 1 + ecc γ q v by linarith only [hr])
  rw [len_sq]
  exact (le_div_iff₀ hq).mpr (by linarith only [hm])

theorem alpha_symm (γ : ℝ) (q v : Vec d) : alpha γ q (-v) = alpha γ q v := by
  simp [alpha,sqLen]

theorem ecc_symm (γ : ℝ) (q v : Vec d) : ecc γ q (-v) = ecc γ q v := by
  have e : dot q (-v) = -dot q v := by simp [dot]
  have s : sqLen (-v) = sqLen v := by simp [sqLen]
  simp [ecc,eccVec,s,e,neg_div]

end SJSUAnalysis.Orbital
end
