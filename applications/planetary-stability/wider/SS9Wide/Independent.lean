/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Gauge
public import SS9Wide.Weights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simultaneous independent errors with a distinct physical width per component
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Coeff SS9L SS9L.Size

theorem rescale_pick (z : State 3) (j : Label 3) :
    |pick (scale (1/32) z) j| = (uniform (Join.address j) : ℝ) / 32 * |pick z j| := by
  obtain ⟨b,i,a⟩ := j
  unfold uniform
  rw [Join.address_apply]
  fin_cases b
  · have e : a.val + 3*i.val + 27*(0:Fin 2).val < 27 := by omega
    change |z.1 i a| = ((if a.val + 3*i.val + 27*(0:Fin 2).val < 27 then 32 else 1 : ℕ) : ℝ)
      / 32 * |z.1 i a|
    rw [ite_eq_left e]
    norm_num
  · have e : ¬ a.val + 3*i.val + 27*(1:Fin 2).val < 27 := by omega
    change |(1/32:ℝ) * z.2 i a| =
      ((if a.val + 3*i.val + 27*(1:Fin 2).val < 27 then 32 else 1 : ℕ) : ℝ)
        / 32 * |z.2 i a|
    rw [ite_eq_right e]
    norm_num [abs_mul]

theorem weighted_box {x₀ : State 3}
    (box : InBox widths (1/10^30) (x₀ - initial)) :
    InBox boxWeights (1/10^30/32) (shift x₀) := by
  intro j
  rw [shift,rescale_pick]
  refine (mul_le_mul_of_nonneg_left (box j)
    (div_nonneg (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 32))).trans (le_of_eq ?_)
  rw [boxWeights,Nat.cast_mul]
  ring

theorem independent_ok {x₀ : State 3} (box : InBox widths (1/10^30) (x₀ - initial)) :
    costOf (shift x₀) ≤ allowance := by
  have inside := weighted_box box
  have pos : (0:ℝ) ≤ 1/10^30/32 := by norm_num
  have left := weighted_action profile_inverse pos inside
  have right := weighted_action profile_total pos inside
  exact (add_le_add (mul_le_mul_of_nonneg_left left (by norm_num : (0:ℝ) ≤ 31)) right).trans
    (by norm_num [startWeight,totalWeight,allowance])

variable {m n : ℕ} {u v w z : SS9.Wide.Node}

theorem independent (h : Part 0 19200000 n u v) (g : Part 19200000 128000000 m w z)
    (matchFrames : Interface u v w) (x₀ : State 3)
    (box : InBox widths (1/10^30) (x₀ - initial)) : Detailed x₀ 1000000 :=
  shaped h g matchFrames x₀ (independent_ok box)

end SS9Wide
end
end
