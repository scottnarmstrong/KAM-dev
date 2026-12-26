/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Totals
public import SS9Wide.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sum-of-absolute-values bounds for the coefficient residual

Keep both the maximum and the sum of magnitudes. The sum controls
an error specified separately for each of the 54 columns.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Coeff SS9.Join

def totalSize (z : State 3) : ℝ := ∑ i, |pick z i|

theorem total_add (v w : State 3) : totalSize (v+w) ≤ totalSize v + totalSize w := by
  unfold totalSize
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [pick_add]
  exact abs_add_le _ _

theorem total_max (v : State 3) : totalSize v ≤ 54 * ‖v‖ := by
  apply le_trans (b := ∑ _i : Label 3, ‖v‖)
  · exact Finset.sum_le_sum (fun i _ ↦ pick_bound v i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  norm_num [Label,Fintype.card_prod]

theorem total_gap {x y : State 3} {δ : ℝ} (near : ‖x - y‖ ≤ δ) :
    totalSize x ≤ 54*δ + totalSize y := by
  have b := total_add (x-y) y
  rw [sub_add_cancel] at b
  exact b.trans (add_le_add_left ((total_max _).trans
    (mul_le_mul_of_nonneg_left near (by norm_num))) _)

theorem weighted_total {P : Rows} {w : ℕ → ℕ} {r : ℤ} {ρ : ℝ} {z : State 3}
    (h : totalWeightOf P w ≤ r * unit) (pos : 0 ≤ ρ) (input : InBox w ρ z) :
    totalSize (act P z) ≤ (r:ℝ) * ρ := by
  have u : (0:ℝ) < unit := by norm_num [unit]
  have pay : (totalWeightOf P w:ℝ) / unit ≤ r := by
    rw [div_le_iff₀ u]
    exact_mod_cast h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right pay pos)
  rw [totalWeightOf,sumTo_real,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [act,read_row,weighted,sumTo_real,Finset.sum_div,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (input j) (abs_nonneg _)).trans (le_of_eq ?_)
  simp only [Join.square,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,abs_div,abs_of_pos u,
    Int.cast_mul,Int.natCast_natAbs,Int.cast_abs,Int.cast_natCast]
  ring

theorem change_total (z : State 3) :
    totalSize (act Later.data.change z) ≤ 4174 * ‖z‖ := by
  have test : InBox (fun _ ↦ 1) ‖z‖ z := by
    intro i
    simpa only [Nat.cast_one,one_mul] using pick_bound z i
  exact (weighted_total change_sum (norm_nonneg _) test).trans (le_of_eq (by norm_num))

structure Windows (x₀ : State 3) (a b c d : ℝ) : Prop extends Window x₀ a b where
  startSum : totalSize (act proposed (shift x₀)) ≤ c
  totalSum : totalSize (act Later.data.total (shift x₀)) ≤ d

theorem uniform_windows {x₀ : State 3} {ρ : ℝ} (box : ‖x₀ - initial‖ ≤ ρ) :
    Windows x₀ (17490471 * ρ) (171654111 * ρ) (50362116 * ρ) (3234585955 * ρ) := by
  have pos := div_nonneg ((norm_nonneg _).trans box) (by norm_num : (0:ℝ) ≤ 32)
  have input : InBox uniform (ρ / 32) (shift x₀) := physical_box box
  refine ⟨uniform_window box,?_,?_⟩
  · exact (weighted_total inverse_sum pos input).trans (le_of_eq (by push_cast; ring))
  · exact (weighted_total product_sum pos input).trans (le_of_eq (by push_cast; ring))

end SS9Wide
end
end
