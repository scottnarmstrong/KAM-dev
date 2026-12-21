/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Limit the sum of truncated coefficients in a positive quadratic recurrence.
The last radius needed here is the one at the end of the selected prefix.
-/

public section
noncomputable section
namespace SJSUBasis.Radius

/-- A potential for one step. The logarithm controls the discretization error. -/
@[expose] def potential (y : ℝ) : ℝ := Real.log y / 125 - 1/y

theorem increment {x y s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (hcap : s ≤ 1/125)
    (hy : x + s*x^2 ≤ y) : s ≤ potential y - potential x := by
  have hxy : x ≤ y := le_trans (le_add_of_nonneg_right (by positivity)) hy
  have hz : 0 < y := hx.trans_le hxy
  have h : s ≤ 1/x - 1/y + s*(1-x/y) := by
    field_simp
    linarith
  have hp : 0 ≤ 1 - x/y := sub_nonneg.mpr ((div_le_one hz).mpr hxy)
  have he := Real.log_le_sub_one_of_pos (div_pos hx hz)
  rw [Real.log_div hx.ne' hz.ne'] at he
  unfold potential
  linarith [mul_le_mul_of_nonneg_right hcap hp]

theorem start {x : ℝ} (h : 1 ≤ x) : -1 ≤ potential x := by
  have hx : 0 < x := by linarith
  have t := (div_le_one hx).mpr h
  unfold potential
  linarith [Real.log_nonneg h]

theorem stop {x : ℝ} (h : 0 < x) (k : x ≤ 9 * 10^14) : potential x ≤ 8/25 := by
  have hx : x ≤ (6/5:ℝ)^200 := k.trans (by norm_num)
  have hlog := Real.log_le_log h hx
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have h6 := Real.log_le_sub_one_of_pos (x := 6/5) (by norm_num)
  unfold potential
  linarith [one_div_pos.mpr h]

open Finset in
theorem total {n : ℕ} (y s : ℕ → ℝ) (h0 : 1 ≤ y 0) (hy : y n ≤ 9 * 10^14)
    (hstep : ∀ i < n, 0 ≤ s i ∧ s i ≤ 1/125 ∧ y i + s i*y i^2 ≤ y (i+1)) :
    ∑ i ∈ range n, s i ≤ 33/25 := by
  have aux (k : ℕ) (hk : k ≤ n) :
      0 < y k ∧ ∑ i ∈ range k, s i ≤ potential (y k) - potential (y 0) := by
    induction k with
    | zero => exact ⟨by linarith, by simp⟩
    | succ k ih =>
      obtain ⟨hp,ha⟩ := ih (by omega)
      obtain ⟨hs,hc,hr⟩ := hstep k hk
      have hyk : 0 < y (k+1) := lt_of_lt_of_le (by positivity) hr
      rw [sum_range_succ]
      exact ⟨hyk,by linarith [increment hp hs hc hr]⟩
  obtain ⟨hz,hu⟩ := aux n le_rfl
  linarith [start h0,stop hz hy]

end SJSUBasis.Radius
end
