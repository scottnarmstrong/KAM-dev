/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Connections
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integer row sums and the matrix of the residual of a proposed inverse. -/
public section
noncomputable section
namespace SJSUPacked
open SJSUAnalysis

@[expose] def magnitude (F : MatrixI) (i : Idx) := ∑ j : Idx, (F i j).natAbs
@[expose] def matrixMul (P F : MatrixI) : MatrixI := fun i j ↦ ∑ k : Idx, P i k * F k j
@[expose] def identityI (e : ℕ) : MatrixI := fun i j ↦ if i = j then 2^e else 0
@[expose] def diffI (P F : MatrixI) := identityI 128 - matrixMul P F

theorem pick_combine (z : Idx → Phase) (w : Phase) (i : Idx) :
    pick (combine z w) i = ∑ j, pick w j * pick (z j) i := by
  unfold pick
  split
  · rw [combine_fst]
    simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pick]
  rw [combine_snd]
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pick]

theorem read_row (F : MatrixI) (e : ℕ) (w : Phase) (i : Idx) :
    pick (readMap F e w) i = ∑ j, pick w j * ((F i j:ℝ)/2^e) := by
  rw [readMap,columns_apply,pick_combine]
  simp only [read_pick,byColumn]

theorem row_bound (F : MatrixI) (e : ℕ) (w : Phase) (i : Idx) :
    |pick (readMap F e w) i| ≤ ((magnitude F i:ℝ)/2^e) * ‖w‖ := by
  rw [read_row,magnitude,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^e),mul_comm]
  exact mul_le_mul (div_le_div_of_nonneg_right (int_bound (le_refl _)) (by positivity))
    (pick_bound _ _) (abs_nonneg _) (by positivity)

theorem read_bound {F : MatrixI} {e : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, (magnitude F i:ℝ) ≤ r * 2^e) (w : Phase) :
    ‖readMap F e w‖ ≤ r * ‖w‖ := by
  apply phase_bound (mul_nonneg hr (norm_nonneg w))
  intro i
  exact (row_bound _ _ _ _).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mpr (h i)) (norm_nonneg _))

theorem read_identity (e : ℕ) (w : Phase) (i : Idx) :
    pick (readMap (identityI e) e w) i = pick w i := by
  rw [read_row]
  simp [identityI,mul_ite,ite_div]

theorem read_difference (F G : MatrixI) (e : ℕ) (w : Phase) (i : Idx) :
    pick (readMap (F-G) e w) i =
    pick (readMap F e w) i - pick (readMap G e w) i := by
  simp only [read_row,Pi.sub_apply,Int.cast_sub,sub_div,mul_sub,Finset.sum_sub_distrib]

theorem read_product (P F : MatrixI) (a b : ℕ) (w : Phase) (i : Idx) :
    pick (readMap (matrixMul P F) (a+b) w) i =
      pick (readMap P a (readMap F b w)) i := by
  rw [read_row,read_row]
  simp only [matrixMul,Int.cast_sum,Int.cast_mul,Finset.sum_div,Finset.mul_sum,
    read_row,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem discrepancy (P F : MatrixI) (w : Phase) (i : Idx) :
    pick (w-readMap P 32 (readMap F 96 w)) i =
      pick (readMap (diffI P F) 128 w) i := by
  rw [diffI,read_difference,read_identity,pick_sub,← read_product]

structure InverseRows (F P : MatrixI) (b p : ℕ) : Prop where
  frame : ∀ i, magnitude F i ≤ b
  inverse : ∀ i, magnitude P i ≤ p
  residual : ∀ i, magnitude (diffI P F) i ≤ 2^116

theorem InverseRows.rounded {u : Corner} {P : MatrixI} {b p : ℕ}
    (h : InverseRows u.F P b p) :
    RoundedFrame (readCorner u) ((b:ℝ)/2^96) ((p:ℝ)/2^32) (1/2^12) (18/2^60) := by
  refine ⟨?_,readMap P 32,readMap u.F 96,?_,?_,?_⟩
  · apply read_bound (by positivity)
    intro i
    rw [div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast h.frame i
  · apply read_bound (by positivity)
    intro i
    rw [div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast h.inverse i
  · intro w
    apply phase_bound (by positivity)
    intro i
    rw [discrepancy]
    have hb : (magnitude (diffI P u.F) i:ℝ) ≤ 2^116 := by exact_mod_cast h.residual i
    apply (row_bound _ _ _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
    exact (div_le_div_of_nonneg_right hb (by positivity)).trans (by norm_num)
  intro w
  rw [show (readCorner u).frame = readMap u.F 96 from rfl,sub_self,norm_zero]
  positivity

end SJSUPacked
end
