/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Radial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Restoring the exact sum of squares. -/
public section
noncomputable section
namespace SJSUAnalysis.Radial
open Set Edge
variable {κ x y z r α : ℝ} {d : ℕ}

theorem weight_derivative (κ : ℝ) (hx : 4 ≤ x) :
    HasDerivAt (weight κ) (-(3*κ)/(2*Real.sqrt x^5)) x := by
  have hp : 0 < x := by linarith only [hx]
  have hsp := Real.sqrt_pos.mpr hp
  have dh := (hasDerivAt_const x κ).div
    (((hasDerivAt_id' x).sqrt hp.ne').pow 3) (pow_ne_zero _ hsp.ne')
  convert dh using 1
  all_goals try rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem weight_lip (hk : κ ∈ Icc (39:ℝ) 40) (hx : 4 ≤ x) (hy : 4 ≤ y) :
    |weight κ x - weight κ y| ≤ 2 * |x-y| := by
  have hb (s : ℝ) (a : s ∈ Ici (4:ℝ)) : ‖-(3*κ)/(2*Real.sqrt s^5)‖ ≤ 2 := by
    have hh := sqrtTwo a
    have hs : 0 < Real.sqrt s := by linarith only [hh]
    have hk0 : 0 ≤ κ := by linarith only [hk.1]
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 3*κ),
      abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt s^5)]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hk.2,pow_le_pow_left₀ (by norm_num) hh 5]
  have h := (convex_Ici (4:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s a ↦ (weight_derivative κ a).hasDerivWithinAt) hb hy hx
  simpa only [Real.norm_eq_abs] using h

/-- Scalar polynomials and their derivatives for a directed edge. -/
structure Functions where
  S : ℝ → ℝ
  W : ℝ → ℝ
  Sp : ℝ → ℝ
  Wp : ℝ → ℝ

/-- Tests on the input polynomials. L is the lower bound on S. -/
structure Tests (κ : ℝ) (a : ℝ → Vec d) (p : Functions) (L z r α : ℝ) : Prop where
  range : ∀ t ∈ window, p.S t ∈ Icc L 1536
  proximity : ∀ t ∈ window, |p.S t - sqLen (a t)| ≤ α
  positive : 0 ≤ p.W 0
  initial : |(p.S 0)^3*(p.W 0)^2-κ^2| ≤ z
  ds : ∀ t ∈ window, HasDerivAt p.S (p.Sp t) t
  dw : ∀ t ∈ window, HasDerivAt p.W (p.Wp t) t
  differential : ∀ t ∈ window, |defect (p.S t) (p.W t) (p.Sp t) (p.Wp t)| ≤ r

namespace Tests
variable {a : ℝ → Vec d} {p : Functions} {L t : ℝ} (h : Tests κ a p L z r α)
include h

theorem lower (ht : t ∈ window) : L-α ≤ sqLen (a t) :=
  by linarith only [(h.range t ht).1, (le_abs_self _).trans (h.proximity t ht)]

theorem error (hk : κ ∈ Icc (39:ℝ) 40) (hl : 5 ≤ L) (ha : α ≤ 1/1000) (ht : t ∈ window) :
    |p.W t - weight κ (sqLen (a t))| ≤ estimate z r α := by
  have hh (s : ℝ) (hs : s ∈ window) : p.S s ∈ Icc (5:ℝ) 1536 :=
    ⟨hl.trans (h.range s hs).1,(h.range s hs).2⟩
  have h₁ := uniform hk.1 hh h.positive h.initial h.ds h.dw h.differential ht
  have h₂ := weight_lip hk (show 4 ≤ p.S t by linarith only [(hh t ht).1])
    (show 4 ≤ sqLen (a t) by linarith only [h.lower ht,hl,ha])
  exact (abs_sub_le _ (weight κ (p.S t)) _).trans
    (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left (h.proximity _ ht) (by norm_num))))

theorem upper (ha : α ≤ 1/1000) (ht : t ∈ window) : ‖a t‖ ≤ 40 := by
  apply (norm_le_len _).trans
  apply le_of_sq_le_sq _ (by norm_num)
  rw [len_sq]
  linarith only [(h.range t ht).2, (abs_le.mp (h.proximity t ht)).1,ha]

theorem force (hk : κ ∈ Icc (39:ℝ) 40) (hl : 5 ≤ L) (ha : α ≤ 1/1000) (ht : t ∈ window) :
    ‖gravity κ (a t) - p.W t • a t‖ ≤ estimate z r α * 40 := by
  change ‖weight κ (sqLen (a t)) • a t - p.W t • a t‖ ≤ _
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  exact mul_le_mul (h.error hk hl ha ht) (h.upper ha ht) (norm_nonneg _)
    ((abs_nonneg _).trans (h.error hk hl ha ht))

end Tests
end SJSUAnalysis.Radial
end
