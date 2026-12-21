/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.NodeProof
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Physical displacements on two starting frames. A proposed coefficient
matrix converts a displacement to frame coordinates. Both its row sums
and the error of this conversion are checked in integer arithmetic.
-/

public section
namespace SJSUDirections
open SJSUAnalysis SJSUPacked SJSUReplay

/-- The state grid for the displacements and their proposed preimages has 100
fractional bits. The two starting frames have 96 fractional bits. -/
@[expose] def scaled (rev : Bool) (X : MatrixI) : MatrixI := fun i j =>
  if rev && i.1 != 0 then -(2^96 * X i j) else 2^96 * X i j

@[expose] def error (rev : Bool) (X F W : MatrixI) : MatrixI := fun i j =>
  scaled rev X i j - sum12 fun k => F i k * W k j

@[expose] def cap (rev : Bool) : ℕ := if rev then 736 else 774

@[expose] def check (rev : Bool) (X F W : MatrixI) : Bool :=
  all12 fun i => decide (SJSUReplay.norm (W i) * 10^17 ≤ cap rev * 2^100 ∧
    SJSUReplay.norm (error rev X F W i) * 10^25 ≤ 2^196)

noncomputable section

@[expose] def orient (rev : Bool) (w : Phase) : Phase :=
  if rev then SJSUAnalysis.flip w else w

theorem orient_row (rev : Bool) (X : MatrixI) (u : Phase) (i : Idx) :
    pick (orient rev (readMap X 100 u)) i = pick (readMap (scaled rev X) (96+100) u) i := by
  have he (w : Phase) : pick (orient rev w) i =
      if rev && i.1 != 0 then -pick w i else pick w i := by
    cases rev <;> by_cases he : i.1 = 0 <;> simp [orient,SJSUAnalysis.flip,pick,he]
  rw [he,read_row,read_row]
  by_cases h : (rev && i.1 != 0) = true
  · simp only [scaled,ite_eq_left h,Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [scaled,ite_eq_right h,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem discrepancy (rev : Bool) (X F W : MatrixI) (u : Phase) (i : Idx) :
    pick (orient rev (readMap X 100 u) - readMap F 96 (readMap W 100 u)) i =
    pick (readMap (error rev X F W) (96+100) u) i := by
  have e : error rev X F W = scaled rev X - matrixMul F W := by
    funext a b
    rw [error,sum_eq]
    rfl
  rw [e,read_difference,read_product,pick_sub,orient_row]

theorem check_bounds {rev : Bool} {X F W : MatrixI} (h : check rev X F W = true) (u : Phase) :
    ‖readMap W 100 u‖ ≤ (cap rev:ℝ)/10^17 * ‖u‖ ∧
    ‖orient rev (readMap X 100 u) - readMap F 96 (readMap W 100 u)‖ ≤ 1/10^25 * ‖u‖ := by
  have rows (i : Idx) := of_decide_eq_true (all12_true h i)
  constructor
  · apply read_bound (by positivity)
    intro i
    rw [← SJSUReplay.norm_eq,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast (rows i).1
  apply phase_bound (by positivity)
  intro i
  rw [discrepancy]
  apply (row_bound _ _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← SJSUReplay.norm_eq]
  exact_mod_cast (rows i).2

end
end SJSUDirections
