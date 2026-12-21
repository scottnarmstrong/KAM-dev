/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The weight paid by a prefix is at most the sum computed from all 400 rows.
For the scalar sum only, extend both nonnegative sequences by zero after
the last term. No path, inverse or equation after the cutoff is required.
-/

public section
noncomputable section
namespace SJSUReplay.Method
open PlanarSummary SJSUPacked SJSUAnalysis SJSUAnalysis.PlanarRecords
open Finset

abbrev Bound := Nat → Nat

@[expose] def left (b : Bound) (n i : Nat) := if i < n then b i else 0
@[expose] def right (p : Bound) (n i : Nat) := if i ≤ n then p i else 0

theorem cover_index {k : Nat} {rs : List Row} {b p : Bound}
    (len : k+10000*rs.length = 4000000)
    (h : ∀ i, i < 10000*rs.length →
      b (k+i) ≤ ((budget rs.toArray i).frame+1)*2^48 ∧
      p (k+i+1) ≤ (budget rs.toArray i).inverse) :
    Covered b p 4000000 k rs := by
  induction rs generalizing k with
  | nil =>
    rw [Covered]
    simpa using len
  | cons r rs ih =>
    rw [Covered]
    rw [List.length_cons] at len h
    constructor
    · intro i hi
      have e := h i (by omega)
      rwa [head_budget _ _ hi] at e
    apply ih (by omega)
    intro i hi
    have e := h (10000+i) (by omega)
    rwa [tail_budget,← Nat.add_assoc] at e

theorem left_nonneg (b : Bound) (i : Nat) : 0 ≤ bNorm b i := by
  unfold bNorm
  positivity

theorem right_nonneg (p : Bound) (i : Nat) : 0 ≤ cNorm p i := by
  unfold cNorm recordC
  positivity

theorem reduced (rev : Bool) : (limits rev).foldl fmt.append empty = summary rev := by
  cases rev
  · exact forwardReduction
  exact backwardReduction

theorem sum_of_cover {b p : Bound} {n : Nat} {rev : Bool}
    (h : Covered (left b n) (right p n) 4000000 0 (limits rev)) (hn : n ≤ 4000000) :
    ∑ i ∈ range n, cNorm p (i+1)*(bNorm b i)^2 ≤ recordZ (summary rev).weighted := by
  have hh := RecordFormat.sum (left_nonneg _) (right_nonneg _) h.covers
    (empty := empty) rfl (reduced rev)
  calc
    _ = ∑ i ∈ range n, cNorm (right p n) (i+1)*(bNorm (left b n) i)^2 := by
      apply sum_congr rfl
      intro i hi
      have elt := mem_range.mp hi
      simp only [cNorm,bNorm,left,right,ite_eq_left elt,ite_eq_left (show i+1 ≤ n from elt)]
    _ ≤ _ := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) ?_) hh
      exact fun _ _ _ => mul_nonneg (right_nonneg _ _) (sq_nonneg _)

variable {α : Type} {mth : Method α} {x : α} {n : Nat} {rev : Bool}

theorem Prefix.weight (h : mth.Prefix rev n x) (hn : n ≤ 4000000) :
    let a := (mth.series x).trace
    ∑ i ∈ range n, cNorm a.inverseCap (i+1)*(bNorm a.frameCap i)^2 ≤
      recordZ (summary rev).weighted := by
  apply sum_of_cover _ hn
  apply cover_index
  · rw [limits_length]
  intro i _
  rw [Nat.zero_add]
  by_cases hi : i < n
  · have hh := h.at_step i hi
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at hh
    rw [left,right,ite_eq_left hi,ite_eq_left (show i+1 ≤ n from hi)]
    exact hh.1.1
  simp only [left,right,ite_eq_right hi,ite_eq_right (show ¬i+1 ≤ n from hi)]
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem costs (hn : n ≤ 4000000) (rev : Bool) :
    Costs n 12000000 (2/10^32) (2/10^16) 1 (2*(1/2^160)) (24/2^96)
      (start (summary rev)) (recordZ (summary rev).weighted) := by
  have h : fits (summary rev) := by
    cases rev
    · exact fitsForward
    exact fitsBackward
  refine {h with total := ?_}
  refine le_trans ?_ h.total
  unfold summed
  have := h.Rpos
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by norm_num))
    (by unfold otherTerms; positivity)

end SJSUReplay.Method
end
