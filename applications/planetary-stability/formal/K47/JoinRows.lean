/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.JoinTest
public import K47.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From checked integer products to row norms

The entry order is state component (position or velocity), body and
Cartesian coordinate, with the Cartesian coordinate changing fastest.
-/

@[expose] public section
noncomputable section
namespace K47.Join
open Coeff

def address : Label 3 ≃ Fin 24 :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) (finProdFinEquiv (m := 4) (n := 3))).trans
    (finProdFinEquiv (m := 2) (n := 12))

theorem address_apply (i : Label 3) :
    (address i).val = i.2.2.val + 3*i.2.1.val + 12*i.1.val := rfl

def square (F : Rows) : Square 3 :=
  fun i j ↦ (elem F (address i) (address j) : ℚ) / unit

theorem sumTo_range (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,ih,Finset.sum_range_succ]

theorem sumTo_cast (f : ℕ → ℤ) :
    (sumTo f 24 : ℚ) = ∑ i : Label 3, (f (address i) : ℚ) := by
  rw [sumTo_range, ← Fin.sum_univ_eq_sum_range,Int.cast_sum]
  exact (address.sum_comp (fun i ↦ (f i.val : ℚ))).symm

theorem unit_pos : (0 : ℚ) < unit := by norm_num [unit]

theorem mag_formula (A : Rows) (i : Label 3) :
    magnitude (square A) i = (size A (address i) : ℚ) / unit := by
  rw [magnitude,size,sumTo_cast,Finset.sum_div]
  simp only [square,abs_div,abs_of_pos unit_pos,Int.natCast_natAbs,Int.cast_abs]

theorem product_formula (A B : Rows) (i j : Label 3) :
    matrixMul (square A) (square B) i j =
      (product A B (address i) (address j) : ℚ) / (unit:ℚ)^2 := by
  rw [matrixMul,product,sumTo_cast,Finset.sum_div]
  simp only [square,div_mul_div_comm,Int.cast_mul,pow_two]

theorem error_formula (A B C : Rows) (i : Label 3) :
    magnitude (matrixMul (square A) (square B) - square C) i =
      (error A B C (address i) : ℚ) / (unit:ℚ)^2 := by
  rw [magnitude,error,sumTo_cast,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.sub_apply,Pi.sub_apply,product_formula,Int.natCast_natAbs,Int.cast_abs,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast,← abs_of_pos (pow_pos unit_pos 2)]
  rw [← abs_div,abs_of_pos (pow_pos unit_pos 2)]
  congr 1
  unfold square
  rw [sub_div,pow_two,mul_div_mul_left _ _ unit_pos.ne']

theorem scan_at {w : Transfer} {i n j : ℕ} (h : scan w i n = true)
    (lo : i ≤ j) (hi : j < i+n) : check w j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show j ≤ i+n by omega) with a | b
    · exact a.symm ▸ h.1
    · exact ih h.2 b

theorem Verified.at_row {w : Transfer} {i n j : ℕ} (h : Verified w i n)
    (lo : i ≤ j) (hi : j < n) : check w j = true := by
  induction h with
  | rows h => exact scan_at h lo hi
  | @join l m u _ _ left right =>
    rcases lt_or_ge j m with h | h
    · exact left lo h
    · exact right h hi

structure Norms (w : Transfer) : Prop where
  change : ∀ i, magnitude (square w.change) i ≤ 46637/100
  total : ∀ i, magnitude (square w.total) i ≤ 492000000
  first : ∀ i, magnitude (matrixMul (square w.next) (square w.change) - square w.last) i
    ≤ 1/10^20
  second : ∀ i, magnitude (matrixMul (square w.total) (square w.start) - square w.change) i
    ≤ 1/10^20

theorem error_bound {A B C : Rows} {i : Label 3}
    (c : 10^20 * error A B C (address i) ≤ (unit:ℤ)^2) :
    magnitude (matrixMul (square A) (square B) - square C) i ≤ 1/10^20 := by
  have d : 10^20 * (error A B C (address i):ℚ) ≤ (unit:ℚ)^2 := by exact_mod_cast c
  rw [error_formula,div_le_div_iff₀ (pow_pos unit_pos 2) (by norm_num),one_mul,mul_comm]
  exact d

theorem Verified.norms {w : Transfer} (h : Verified w 0 24) : Norms w := by
  have rows (i : Label 3) := h.at_row (Nat.zero_le (address i).val) (address i).isLt
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at rows
  constructor
  · intro i
    rw [mag_formula,div_le_div_iff₀ unit_pos (by norm_num),mul_comm]
    exact_mod_cast (rows i).1.1.1
  · intro i
    rw [mag_formula,div_le_iff₀ unit_pos]
    exact_mod_cast (rows i).1.1.2
  · exact fun i ↦ error_bound (rows i).1.2
  · exact fun i ↦ error_bound (rows i).2

end K47.Join
end
end
