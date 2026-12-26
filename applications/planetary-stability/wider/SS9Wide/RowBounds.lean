/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Tables
public import SS9.JoinTransport
public import SS9.LocalExistence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified inverse and weighted action estimates in physical units

Only the epoch frame and the stored product across the join enter here.
All 54 initial coordinates can vary independently in a weighted box.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Coeff SS9.Join

theorem range_at {test : ℕ → Bool} {i n j : ℕ} (h : rangeTest test i n = true)
    (lo : i ≤ j) (hi : j < i+n) : test j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rangeTest,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show j ≤ i+n by omega) with a | b
    · exact a.symm ▸ h.1
    · exact ih h.2 b

theorem Verified.get {test : ℕ → Bool} {i n j : ℕ} (h : SS9Wide.Verified test i n)
    (lo : i ≤ j) (hi : j < n) : test j = true := by
  induction h with
  | rows h => exact range_at h lo hi
  | @join l m u _ _ left right =>
    rcases lt_or_ge j m with h | h
    · exact left lo h
    · exact right h hi

theorem defect_formula (P F : Rows) (i : Label 3) :
    magnitude (discrepancy (Join.square P) (Join.square F)) i =
      (defect P F (address i) : ℚ) / (unit:ℚ)^2 := by
  rw [magnitude,defect,sumTo_cast,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have eq : (address i).val = (address j).val ↔ i = j := by
    rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq]
  rw [discrepancy,Pi.sub_apply,Pi.sub_apply,product_formula,Int.natCast_natAbs,Int.cast_abs,
    Int.cast_sub,← abs_of_pos (pow_pos unit_pos 2)]
  rw [← abs_div,abs_of_pos (pow_pos unit_pos 2),abs_sub_comm]
  unfold eye
  simp only [eq]
  split <;> simp [sub_div,unit_pos.ne']

theorem inverse_residual {P F : Rows}
    (h : ∀ i, i < 54 → 10^20 * defect P F i ≤ (unit:ℤ)^2) (w : State 3) :
    ‖w - act P (act F w)‖ ≤ 1/10^20 * ‖w‖ := by
  refine phase_bound (mul_nonneg (by norm_num) (norm_nonneg _)) ?_
  intro i
  have t := h _ (address i).isLt
  have a : magnitude (discrepancy (Join.square P) (Join.square F)) i ≤ 1/10^20 := by
    rw [defect_formula,div_le_div_iff₀ (pow_pos unit_pos 2) (by norm_num),one_mul,mul_comm]
    exact_mod_cast t
  unfold act
  rw [Coeff.residual]
  apply (row_bound _ _ _).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have b := (Rat.cast_le (K := ℝ)).mpr a
  norm_num at b ⊢
  exact b

theorem sumTo_real (f : ℕ → ℤ) :
    (sumTo f 54 : ℝ) = ∑ i : Label 3, (f (address i) : ℝ) := by
  rw [sumTo_range, ← Fin.sum_univ_eq_sum_range,Int.cast_sum]
  exact (address.sum_comp (fun i ↦ (f i.val : ℝ))).symm

def InBox (w : ℕ → ℕ) (ρ : ℝ) (z : State 3) :=
  ∀ j, |pick z j| ≤ (w (address j) : ℝ) * ρ

theorem weighted_action {P : Rows} {w : ℕ → ℕ} {r : ℕ} {ρ : ℝ} {z : State 3}
    (h : SS9Wide.Verified (weightedTest P w r) 0 54)
    (pos : 0 ≤ ρ) (input : InBox w ρ z) :
    ‖act P z‖ ≤ (r:ℝ) * ρ := by
  refine phase_bound (mul_nonneg (Nat.cast_nonneg _) pos) ?_
  intro i
  have t := h.get (Nat.zero_le (address i).val) (address i).isLt
  simp only [weightedTest,decide_eq_true_eq] at t
  have u : (0:ℝ) < unit := by norm_num [unit]
  have pay : (weighted P w (address i):ℝ) / unit ≤ r := by
    rw [div_le_iff₀ u]
    exact_mod_cast t
  rw [act,read_row]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right pay pos))
  rw [weighted,sumTo_real,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (input j) (abs_nonneg _)).trans (le_of_eq ?_)
  simp only [Join.square,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,abs_div,abs_of_pos u,
    Int.cast_mul,Int.natCast_natAbs,Int.cast_abs,Int.cast_natCast]
  ring

theorem physical_box {z : State 3} {ρ : ℝ} (box : ‖z‖ ≤ ρ) :
    InBox uniform (ρ / 32) (scale (1/32) z) := by
  rintro ⟨b,i,a⟩
  have h := (pick_bound z (b,i,a)).trans box
  unfold uniform
  rw [address_apply]
  fin_cases b
  · have e : a.val + 3*i.val + 27*(0:Fin 2).val < 27 := by omega
    change |z.1 i a| ≤ ((if a.val + 3*i.val + 27*(0:Fin 2).val < 27 then 32 else 1 : ℕ) : ℝ) * _
    change |z.1 i a| ≤ ρ at h
    rw [ite_eq_left e]
    norm_num
    linarith
  · have e : ¬ a.val + 3*i.val + 27*(1:Fin 2).val < 27 := by omega
    change |(1/32:ℝ) * z.2 i a| ≤
      ((if a.val + 3*i.val + 27*(1:Fin 2).val < 27 then 32 else 1 : ℕ) : ℝ) * _
    change |z.2 i a| ≤ ρ at h
    rw [ite_eq_right e]
    norm_num [abs_mul]
    linarith

end SS9Wide
end
end
