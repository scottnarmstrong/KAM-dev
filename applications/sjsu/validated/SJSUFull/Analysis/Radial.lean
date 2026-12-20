/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Checked
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Turning the algebraic initial test and the polynomial derivative defect
into a uniform bound for the radial multiplier. The approximate squared
radius S can be the exact sum of squares or a rounded approximation.
-/
public section
noncomputable section
namespace SJSUAnalysis.Radial
open Set
variable {κ r z α : ℝ} {S W Sp Wp : ℝ → ℝ}

@[expose] def weight (κ s : ℝ) : ℝ := κ / (Real.sqrt s)^3
@[expose] def defect (s w a b : ℝ) : ℝ := 2*s*b + 3*a*w
@[expose] def estimate (z r α : ℝ) : ℝ := (z/39+5*r)/10 + 2*α

theorem sqrtTwo {s : ℝ} (h : 4 ≤ s) : 2 ≤ Real.sqrt s := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by linarith only [h])]
  linarith only [h]

theorem sqrtTen {s : ℝ} (h : 5 ≤ s) : 10 ≤ Real.sqrt s ^ 3 := by
  have hp := sqrtTwo (by linarith only [h] : 4 ≤ s)
  rw [pow_succ,Real.sq_sqrt (by linarith only [h])]
  exact (show (10:ℝ) = 5*2 by norm_num).trans_le
    (mul_le_mul h hp (by norm_num) (by linarith only [h]))

theorem initial {s w : ℝ} (hk : 39 ≤ κ) (hs : 5 ≤ s) (hw : 0 ≤ w)
    (h : |s^3*w^2-κ^2| ≤ z) : |Real.sqrt s^3*w - κ| ≤ z/39 := by
  let a := Real.sqrt s^3*w
  have hp : 0 ≤ a := by unfold a; positivity
  have eq : a^2 = s^3*w^2 := by
    unfold a
    rw [mul_pow,← pow_mul,Nat.mul_comm, pow_mul,
      Real.sq_sqrt (by linarith only [hs])]
  have hsum : 39 ≤ a+κ := by linarith only [hp,hk]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 39)).mpr
  change |a-κ| * 39 ≤ z
  apply (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans
  rw [← abs_of_nonneg (by linarith only [hsum] : 0 ≤ a+κ), ← abs_mul,mul_comm,← sq_sub_sq,eq]
  exact h

theorem weighted_derivative {s a b : ℝ} (hs : HasDerivAt S a s) (hw : HasDerivAt W b s)
    (h : 5 ≤ S s) :
    HasDerivAt (fun t ↦ Real.sqrt (S t)^3 * W t)
      (Real.sqrt (S s)/2 * defect (S s) (W s) a b) s := by
  have hp : 0 < S s := by linarith only [h]
  have hsp := Real.sqrt_pos.mpr hp
  have dh := ((hs.sqrt hp.ne').pow 3).mul hw
  convert dh using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  unfold defect
  field_simp
  have hq := Real.sq_sqrt hp.le
  linear_combination (-2 * Real.sqrt (S s)^2 * b) * hq

theorem uniform (hk : 39 ≤ κ)
    (h : ∀ t ∈ window, S t ∈ Icc (5:ℝ) 1536) (hw0 : 0 ≤ W 0)
    (htest : |(S 0)^3*(W 0)^2-κ^2| ≤ z)
    (ds : ∀ t ∈ window, HasDerivAt S (Sp t) t)
    (dw : ∀ t ∈ window, HasDerivAt W (Wp t) t)
    (hd : ∀ t ∈ window, |defect (S t) (W t) (Sp t) (Wp t)| ≤ r) {t : ℝ}
    (ht : t ∈ window) : |W t - weight κ (S t)| ≤ (z/39+5*r)/10 := by
  have h0 := initial hk (h _ atStart).1 hw0 htest
  have hb (s : ℝ) (a : s ∈ Ico (0:ℝ) (1/4)) :
      ‖Real.sqrt (S s)/2 * defect (S s) (W s) (Sp s) (Wp s)‖ ≤ 20*r := by
    have ha : s ∈ window := Ico_subset_Icc_self a
    have upper : Real.sqrt (S s) ≤ 40 := (Real.sqrt_le_iff).mpr
      ⟨by norm_num, (h s ha).2.trans (by norm_num)⟩
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (S s)/2)]
    exact mul_le_mul (by linarith only [upper]) (hd s ha) (abs_nonneg _) (by norm_num)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s a ↦ (weighted_derivative (ds s a) (dw s a) (h s a).1).hasDerivWithinAt) hb t ht
  rw [Real.norm_eq_abs,sub_zero] at he
  have hr := (abs_nonneg _).trans (hd t ht)
  have hh : |Real.sqrt (S t)^3*W t - κ| ≤ z/39+5*r := by
    apply (abs_sub_le _ (Real.sqrt (S 0)^3*W 0) _).trans
    linarith only [h0,he,mul_le_mul_of_nonneg_right ht.2 hr]
  have hl := sqrtTen (h t ht).1
  have hsp : 0 < Real.sqrt (S t)^3 := by linarith only [hl]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10)).mpr
  apply (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans
  rw [← abs_of_pos hsp,← abs_mul, weight, sub_mul,div_mul_cancel₀ _ hsp.ne',mul_comm]
  exact hh

end SJSUAnalysis.Radial
end
