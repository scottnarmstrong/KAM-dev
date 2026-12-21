/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A short total variation estimate controls both directions at once.
-/

public section
noncomputable section
namespace SJSUShear
open Finset

private theorem oscillation {n a b : ℕ} (u e : ℕ → ℝ)
    (step : ∀ i < n, |u (i+1)-u i| ≤ e i) (ha : a ≤ b) (hb : b ≤ n) :
    |u b-u a| ≤ ∑ i ∈ range n, e i := by
  have aux (k : ℕ) (hk : k ≤ n) (hl : a ≤ k) :
      |u k-u a| ≤ ∑ i ∈ range k, e i := by
    induction k, hl using Nat.le_induction with
    | base =>
      rw [sub_self,abs_zero]
      exact sum_nonneg (fun i hi ↦ (abs_nonneg _).trans
        (step i ((mem_range.mp hi).trans_le hk)))
    | succ k _ ih =>
      rw [sum_range_succ]
      have h := abs_sub_le (u (k+1)) (u k) (u a)
      linarith [step k hk,ih (by omega)]
  exact (aux b hb ha).trans (sum_le_sum_of_subset_of_nonneg (range_mono hb)
    (fun i hi _ ↦ (abs_nonneg _).trans (step i (mem_range.mp hi))))

theorem stability {E : Type*} [NormedAddCommGroup E] {n a b : ℕ}
    (w : ℕ → E) (δ : ℕ → ℝ) (total : ∑ i ∈ range n, δ i ≤ 1/101)
    (hp : ∀ i < n, 0 ≤ δ i)
    (step : ∀ i < n, ‖w (i+1)-w i‖ ≤ δ i * ‖w i‖)
    (ha : a ≤ n) (hb : b ≤ n) : ‖w b‖ ≤ (101/100) * ‖w a‖ := by
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (range (n+1)) (fun l ↦ ‖w l‖)
    ⟨0,by simp⟩
  have kn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have bound (i : ℕ) (hi : i < n) :
      |‖w (i+1)‖ - ‖w i‖| ≤ δ i * ‖w k‖ := by
    have le := hmax i (mem_range.mpr (by omega))
    exact (abs_norm_sub_norm_le _ _).trans
      ((step i hi).trans (mul_le_mul_of_nonneg_left le (hp i hi)))
  have cmp : |‖w k‖-‖w a‖| ≤ ∑ i ∈ range n, δ i * ‖w k‖ := by
    rcases le_total a k with h|h
    · exact oscillation (fun l ↦ ‖w l‖) _ bound h kn
    rw [abs_sub_comm]
    exact oscillation (fun l ↦ ‖w l‖) _ bound h ha
  rw [← sum_mul] at cmp
  have he := (le_abs_self _).trans (cmp.trans
    (mul_le_mul_of_nonneg_right total (norm_nonneg _)))
  exact (hmax b (mem_range.mpr (by omega))).trans (by linarith)

end SJSUShear
end
