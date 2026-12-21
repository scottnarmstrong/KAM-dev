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
The time horizon sets the truncation level. The estimate uses the radii only
through the penultimate vertex.
-/

public section
noncomputable section
namespace SJSUShear
open Finset

@[expose] def cut (T : ℝ) := 11/(10*T)

@[expose] def potential (T y : ℝ) := cut T * Real.log y - 1/y

variable {T x y u : ℝ}

theorem cut_pos (ht : 2000 ≤ T) : 0 < cut T :=
  div_pos (by norm_num) (by linarith)

theorem increment (hx : 0 < x) (hu : 0 ≤ u) (hc : u ≤ cut T)
    (hy : x + u*x^2 ≤ y) : u ≤ potential T y - potential T x := by
  have hxy : x ≤ y := le_trans (le_add_of_nonneg_right (by positivity)) hy
  have hz := hx.trans_le hxy
  have aux : u ≤ 1/x - 1/y + u*(1-x/y) := by
    field_simp
    linarith
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hz))
    (hu.trans hc)
  rw [Real.log_div hx.ne' hz.ne'] at h
  have hp := sub_nonneg.mpr ((div_le_one hz).mpr hxy)
  unfold potential
  linarith [mul_le_mul_of_nonneg_right hc hp]

theorem start (ht : 2000 ≤ T) (h : 1 ≤ x) : -1 ≤ potential T x := by
  have hx : 0 < x := by linarith
  unfold potential
  linarith [(div_le_one hx).mpr h,mul_nonneg (cut_pos ht).le (Real.log_nonneg h)]

theorem log_horizon (ht : 2000 ≤ T) : Real.log T ≤ T/100 := by
  have hp : 0 < T := by linarith
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 1000)
    (show (1000:ℝ) ≤ 2^10 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  have g := Real.log_le_sub_one_of_pos (show 0 < T / 1000 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at g
  linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]

theorem stop (ht : 2000 ≤ T) (h : 0 < x) (k : x ≤ T^4) :
    potential T x ≤ 1/20 := by
  have hp : 0 < T := by linarith
  have hl := Real.log_le_log h k
  rw [Real.log_pow] at hl
  have hub : Real.log x ≤ 4*(T/100) := by
    norm_num at hl
    linarith [log_horizon ht]
  have z : cut T * (4*(T/100)) ≤ 1/20 := by
    unfold cut
    field_simp
    linarith
  unfold potential
  linarith [one_div_pos.mpr h,mul_le_mul_of_nonneg_left hub (cut_pos ht).le]

theorem total {n : ℕ} (ht : 2000 ≤ T) (y s : ℕ → ℝ) (h0 : 1 ≤ y 0) (hy : y n ≤ T^4)
    (hstep : ∀ i < n, 0 ≤ s i ∧ s i ≤ cut T ∧ y i + s i*y i^2 ≤ y (i+1)) :
    ∑ i ∈ range n, s i ≤ 21/20 := by
  have aux (k : ℕ) (hk : k ≤ n) :
      0 < y k ∧ ∑ i ∈ range k, s i ≤ potential T (y k) - potential T (y 0) := by
    induction k with
    | zero => exact ⟨by linarith, by simp⟩
    | succ k ih =>
      obtain ⟨hp,ha⟩ := ih (by omega)
      obtain ⟨hs,hc,hr⟩ := hstep k hk
      have hyk : 0 < y (k+1) := lt_of_lt_of_le (by positivity) hr
      rw [sum_range_succ]
      exact ⟨hyk,by linarith [increment hp hs hc hr]⟩
  obtain ⟨hz,hu⟩ := aux n le_rfl
  linarith [start ht h0,stop ht hz hy]

end SJSUShear
end
