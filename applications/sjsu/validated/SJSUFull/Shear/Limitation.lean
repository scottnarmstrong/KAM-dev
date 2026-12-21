/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Pairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Pair every available step of the second quarter with a step of the last
quarter. Leave the final step out, since the argument uses only the local
size test on the input to each step.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUBasis.Radius Finset

variable {T : ℕ} {x : Trial} {ρ : ℝ} {f : ℕ → ℕ → ℝ}

private theorem indices (ht : 2000 ≤ T) (w : ℕ → ℝ) (hw : ∀ i < 4*T, 0 ≤ w i) :
    ∑ k ∈ range (T-1), (w (T+k) + w (3*T+k)) ≤ ∑ k ∈ range (4*T-1), w k := by
  rw [sum_add_distrib, show 4*T-1 = 3*T+(T-1) by omega, sum_range_add]
  apply add_le_add_left
  have hm : ∑ k ∈ range (T+(T-1)), w k ≤ ∑ k ∈ range (3*T), w k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i hi _ ↦ hw _ (by have := mem_range.mp hi; omega))
  rw [sum_range_add] at hm
  exact le_trans (le_add_of_nonneg_left (sum_nonneg
    (fun i hi ↦ hw _ (by have := mem_range.mp hi; omega)))) hm

theorem lower (ht : 2000 ≤ T) (h : Progress x T ρ)
    (fits : Fits f x T) (grow : Growth f T) :
    ((T:ℝ)-1) * cut T ≤ ∑ i ∈ range (4*T-1), weight x T i := by
  have hm := indices ht (weight x T) (fun _ hi ↦ weight_nonneg ht h hi)
  have e : ((T:ℝ)-1) * cut T = ∑ _k ∈ range (T-1), cut T := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
  rw [e]
  apply le_trans _ hm
  refine sum_le_sum (fun k hk ↦ ?_)
  have := mem_range.mp hk
  exact pair ht h fits grow (by omega) (by omega) (by omega)

theorem limitation (ht : 2000 ≤ T) (h : Progress x T ρ)
    (fits : Fits f x T) (grow : Growth f T) : ρ < 400/(T:ℝ)^3 := by
  by_contra! hρ
  have hb := (lower ht h fits grow).trans (upper ht h hρ)
  have ht' := years ht
  have hp : (0:ℝ) < T := by linarith
  unfold cut at hb
  field_simp at hb
  linarith

end SJSUShear
end
