/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Accumulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
For the large initial radii only the quadratic term needs the measured
frame norms. One sum over the trajectory bounds the total at R.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Finset
variable {N i : ℕ} {B C : ℕ → ℝ} {M L ε D Q U V R Z : ℝ}

@[expose] def otherTerms (ε D Q U V R : ℝ) :=
  4/15*(ε + D*R + Q*(16*R*(ε/30)+(ε/30)^2)) + U + V*R

@[expose] def summed (N : ℕ) (L ε D Q U V R Z : ℝ) :=
  N*L*otherTerms ε D Q U V R + 4/15*Q*(4*R/3)^2*Z

@[expose] def increments (B C : ℕ → ℝ) (ε D Q U V R : ℝ) (i : ℕ) :=
  delta (B i) (C (i+1)) ε D Q U V R

structure Measurement (B C : ℕ → ℝ) (N : ℕ) (L Z : ℝ) : Prop where
  B0 : ∀ i, i ≤ N → 0 ≤ B i
  C0 : ∀ i, i ≤ N → 0 ≤ C i
  Bmax : ∀ i, i ≤ N → B i ≤ 6
  Cmax : ∀ i, i ≤ N → C i ≤ L
  weighted : ∑ i ∈ range N, C (i+1)*(B i)^2 ≤ Z

structure Costs (N : ℕ) (L ε D Q U V R Z : ℝ) : Prop where
  ε0 : 0 ≤ ε
  D0 : 0 ≤ D
  Q0 : 0 ≤ Q
  U0 : 0 ≤ U
  V0 : 0 ≤ V
  Rpos : 0 < R
  small : 6*(10*R) ≤ 1/10^12
  total : summed N L ε D Q U V R Z ≤ 9/10*R

namespace Costs
variable (h : Costs N L ε D Q U V R Z) (m : Measurement B C N L Z)
include h m

theorem positive (hi : i < N) : 0 ≤ increments B C ε D Q U V R i := by
  have := m.C0 _ hi
  have := h.ε0
  have := h.D0
  have := h.Q0
  have := h.U0
  have := h.V0
  have := h.Rpos
  unfold increments delta forcing
  positivity

theorem inc (hi : i < N) : increments B C ε D Q U V R i ≤
    L*otherTerms ε D Q U V R + 4/15*Q*(4*R/3)^2*(C (i+1)*(B i)^2) := by
  have := m.C0 _ hi
  have := h.ε0
  have := h.D0
  have := h.Q0
  have := h.U0
  have := h.V0
  have := h.Rpos
  have h₁ := mul_le_mul_of_nonneg_right (m.Cmax _ hi)
    (show 0 ≤ otherTerms ε D Q U V R by unfold otherTerms; positivity)
  have h₂ := mul_le_mul_of_nonneg_right (m.Bmax _ hi.le)
    (show 0 ≤ C (i+1)*Q*R*ε by positivity)
  unfold increments delta forcing ell otherTerms
  unfold otherTerms at h₁
  linarith only [h₁,h₂]

theorem accumulation : Accumulation (increments B C ε D Q U V R) N R := by
  have := h.Q0
  refine ⟨h.Rpos,fun _ hi ↦ h.positive m hi, ?_⟩
  apply le_trans _ h.total
  apply le_trans (sum_le_sum (s := range N) fun _ hi ↦ h.inc m (mem_range.mp hi))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_assoc]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left m.weighted (by positivity))

theorem vertex (hi : i ≤ N) : B i * majorant (increments B C ε D Q U V R) R i ≤ 1/10^12 := by
  have := h.Rpos
  apply le_trans _ h.small
  exact mul_le_mul ((m.Bmax i hi)) ((h.accumulation m).cap hi)
    (mul_nonneg (div_nonneg h.Rpos.le ((h.accumulation m).pos hi).le) h.Rpos.le) (by norm_num)

theorem scalar (hi : i < N) :
    let a := increments B C ε D Q U V R
    majorant a R i + delta (B i) (C (i+1)) ε D Q U V (majorant a R i) ≤ majorant a R (i+1) :=
  (h.accumulation m).advance hi le_rfl (fun _ hs ↦ delta_scale
    (m.B0 i hi.le) (m.C0 _ hi) h.ε0 h.D0 h.Q0 h.U0 h.V0 h.Rpos.le hs)

end Costs
end SJSUAnalysis
end
