/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Bidirectional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
The aggregate bound is computed from an ordered list of pairs of natural
numbers. For each block the first bounds the frame at the starting vertices
and the second bounds the proposed inverse at the ending vertices.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Finset
variable {N : ℕ} {B C : ℕ → ℝ} {S T : Type}

/-- An adapter to a concrete log reduction. -/
structure RecordFormat (S T : Type) where
  append : S → T → S
  weight : S → ℕ
  frame : T → ℕ
  inv : T → ℕ
  update : ∀ s t, weight (append s t) = weight s + inv t * (frame t + 1)^2

@[expose] def recordB (n : ℕ) : ℝ := ((n:ℝ)+1)/2^48
@[expose] def recordC (n : ℕ) : ℝ := 1001/1000*n/2^32
@[expose] def recordZ (n : ℕ) : ℝ := 10000*(1001/1000)*n/2^128

namespace RecordFormat
variable {fmt : RecordFormat S T}

/-- Include the first frame and last inverse of each block. This condition
covers the actual matrices. It cannot be inferred from the block data alone. -/
@[expose] def Covers (fmt : RecordFormat S T) (B C : ℕ → ℝ) (N : ℕ) :
    ℕ → List T → Prop
  | k, [] => k = N
  | k, row::rest =>
    (∀ i, i < 10000 → B (k+i) ≤ recordB (fmt.frame row) ∧
      C (k+i+1) ≤ recordC (fmt.inv row)) ∧ Covers fmt B C N (k+10000) rest

@[expose] def cumulative (B C : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, C (i+1)*(B i)^2

theorem rowContribution (fmt : RecordFormat S T) (s : S) (t : T) :
    recordZ (fmt.weight (fmt.append s t)) =
      recordZ (fmt.weight s) + 10000*(recordC (fmt.inv t)*recordB (fmt.frame t)^2) := by
  rw [fmt.update,recordZ,recordZ,recordC,recordB]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  ring

theorem sum_from_coverage (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i)
    {k : ℕ} {rows : List T} (h : fmt.Covers B C N k rows) (s : S) :
    cumulative B C N + recordZ (fmt.weight s) ≤
      cumulative B C k + recordZ (fmt.weight (rows.foldl fmt.append s)) := by
  induction rows generalizing s k with
  | nil =>
    rw [Covers] at h
    rw [h,List.foldl_nil]
  | cons t rows ih =>
    rw [Covers] at h
    have hu := ih h.2 (fmt.append s t)
    have hm : cumulative B C (k+10000) ≤ cumulative B C k +
        10000*(recordC (fmt.inv t)*recordB (fmt.frame t)^2) := by
      unfold cumulative
      rw [sum_range_add]
      apply add_le_add (le_refl _)
      calc
        _ ≤ ∑ _ ∈ range 10000, recordC (fmt.inv t)*recordB (fmt.frame t)^2 := by
          apply sum_le_sum
          intro i hi
          have hr := h.1 i (mem_range.mp hi)
          exact mul_le_mul hr.2 (pow_le_pow_left₀ (hB _) hr.1 2) (sq_nonneg _)
            ((hC _).trans hr.2)
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
    rw [List.foldl_cons]
    rw [rowContribution] at hu
    linarith only [hu,hm]

theorem sum (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i)
    {rows : List T} (h : fmt.Covers B C N 0 rows) {empty final : S}
    (init : fmt.weight empty = 0) (reduce : rows.foldl fmt.append empty = final) :
    ∑ i ∈ range N, C (i+1)*(B i)^2 ≤ recordZ (fmt.weight final) := by
  have ha := sum_from_coverage hB hC h empty
  rw [init,reduce,show recordZ 0 = 0 by norm_num [recordZ],
      show cumulative B C 0 = 0 by simp [cumulative],zero_add,add_zero] at ha
  exact ha

end RecordFormat
end SJSUAnalysis
end
