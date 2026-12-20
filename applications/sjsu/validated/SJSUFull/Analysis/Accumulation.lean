/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Comparison with a variable sequence of nonnegative increments. Only one
evaluation of each polynomial, at R, occurs in the required sum.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Finset
variable {N i : ℕ} {a : ℕ → ℝ} {R : ℝ}

@[expose] def remaining (a : ℕ → ℝ) (R : ℝ) (i : ℕ) :=
  R - ∑ k ∈ range i, a k
@[expose] def majorant (a : ℕ → ℝ) (R : ℝ) (i : ℕ) :=
  R / remaining a R i * R

structure Accumulation (a : ℕ → ℝ) (N : ℕ) (R : ℝ) : Prop where
  positive : 0 < R
  nonnegative : ∀ i, i < N → 0 ≤ a i
  total : ∑ i ∈ range N, a i ≤ 9/10*R

namespace Accumulation
variable (h : Accumulation a N R)
include h

theorem initial : majorant a R 0 = R := by
  simp [majorant, remaining, div_self h.positive.ne']

theorem lower (hi : i ≤ N) : R/10 ≤ remaining a R i := by
  have he : ∑ k ∈ range i, a k ≤ ∑ k ∈ range N, a k :=
    sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun k hk _ ↦ h.nonnegative k (mem_range.mp hk))
  unfold remaining
  linarith only [he,h.total]

theorem pos (hi : i ≤ N) : 0 < remaining a R i :=
  lt_of_lt_of_le (div_pos h.positive (by norm_num)) (h.lower hi)

theorem upper (hi : i ≤ N) : remaining a R i ≤ R :=
  sub_le_self _ (sum_nonneg fun k hk ↦ h.nonnegative k (lt_of_lt_of_le (mem_range.mp hk) hi))

theorem cap (hi : i ≤ N) : majorant a R i ≤ 10*R :=
  mul_le_mul_of_nonneg_right ((div_le_iff₀ (h.pos hi)).mpr (by linarith only [h.lower hi]))
    h.positive.le

theorem advance (hi : i < N) {g : ℝ → ℝ} (atR : g R ≤ a i)
    (scale : ∀ s, 1 ≤ s → g (s*R) ≤ s^2*g R) :
    majorant a R i + g (majorant a R i) ≤ majorant a R (i+1) := by
  let d := remaining a R i
  have hd : 0 < d := h.pos hi.le
  have eq : remaining a R (i+1) = d-a i := by
    rw [remaining,sum_range_succ,← sub_sub]
    rfl
  have he := h.pos (show i+1 ≤ N from hi)
  rw [eq] at he
  have hpos := h.nonnegative i hi
  have inc : g (R/d*R) ≤ (R/d)^2*a i :=
    (scale _ ((one_le_div hd).mpr (h.upper hi.le))).trans
      (mul_le_mul_of_nonneg_left atR (sq_nonneg _))
  have gap : (R/d)^2*a i ≤ R/(d-a i)*R-R/d*R := by
    calc
      _ = R^2*a i / d^2 := by field_simp
      _ ≤ R^2*a i / (d*(d-a i)) := by
        apply div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hpos) (mul_pos hd he)
        rw [sq]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hpos) hd.le
      _ = _ := by field_simp; ring
  rw [majorant,majorant,eq]
  exact le_sub_iff_add_le'.mp (inc.trans gap)

end Accumulation
end SJSUAnalysis
end
