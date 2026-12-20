/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalPath
public import SJSUFull.Analysis.Rounded
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Infinity norm tests for the frame, its rounded copy, and its proposed inverse. -/
public section
noncomputable section
namespace SJSURational
open SJSUAnalysis

abbrev Point (d : ℕ) := Label d → ℚ
abbrev Square (d : ℕ) := Label d → Point d

structure Corner (d : ℕ) where
  z : Point d
  F : Square d
  G : Square d
  P : Square d
  b : ℕ
  p : ℕ

variable {d : ℕ}

@[expose] def readPoint (z : Point d) : State d :=
  (fun i a ↦ z (0,i,a),fun i a ↦ z (1,i,a))

theorem read_pick (z : Point d) (i : Label d) : pick (readPoint z) i = (z i : ℝ) := by
  obtain ⟨b,i,a⟩ := i
  fin_cases b <;> rfl

@[expose] def byColumn (F : Square d) (j : Label d) : Point d := fun i ↦ F i j
@[expose] def readMap (F : Square d) :=
  columnsMap fun j ↦ readPoint (byColumn F j)

@[expose] def readCorner (b : Corner d) : Vertex (Configuration d) :=
  ⟨readPoint b.z,readMap b.F⟩

@[expose] def magnitude (F : Square d) (i : Label d) := ∑ j : Label d, |F i j|
@[expose] def matrixMul (P F : Square d) : Square d := fun i j ↦ ∑ k : Label d, P i k * F k j
@[expose] def eye (d : ℕ) : Square d := fun i j ↦ if i = j then 1 else 0
@[expose] def discrepancy (P F : Square d) := eye d - matrixMul P F

theorem pick_combine (z : Label d → State d) (w : State d) (i : Label d) :
    pick (combine z w) i = ∑ j, pick w j * pick (z j) i := by
  unfold pick
  split
  · rw [combine_fst]
    simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pick]
  rw [combine_snd]
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pick]

theorem read_row (F : Square d) (w : State d) (i : Label d) :
    pick (readMap F w) i = ∑ j, pick w j * (F i j:ℝ) := by
  rw [readMap,columns_apply,pick_combine]
  simp only [read_pick,byColumn]

theorem row_bound (F : Square d) (w : State d) (i : Label d) :
    |pick (readMap F w) i| ≤ (magnitude F i:ℝ) * ‖w‖ := by
  rw [read_row,magnitude,Rat.cast_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,Rat.cast_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (pick_bound _ _) (abs_nonneg _)

theorem read_bound {F : Square d} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, (magnitude F i:ℝ) ≤ r) (w : State d) :
    ‖readMap F w‖ ≤ r * ‖w‖ := by
  apply phase_bound (mul_nonneg hr (norm_nonneg w))
  intro i
  exact (row_bound _ _ _).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

theorem read_identity (w : State d) (i : Label d) :
    pick (readMap (eye d) w) i = pick w i := by
  rw [read_row]
  simp [eye,apply_ite Rat.cast,mul_ite]

theorem read_difference (F G : Square d) (w : State d) (i : Label d) :
    pick (readMap (F-G) w) i =
    pick (readMap F w) i - pick (readMap G w) i := by
  simp only [read_row,Pi.sub_apply,Rat.cast_sub,mul_sub,Finset.sum_sub_distrib]

theorem read_product (P F : Square d) (w : State d) (i : Label d) :
    pick (readMap (matrixMul P F) w) i =
      pick (readMap P (readMap F w)) i := by
  rw [read_row,read_row]
  simp only [matrixMul,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum,read_row,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem residual (P F : Square d) (w : State d) (i : Label d) :
    pick (w-readMap P (readMap F w)) i =
      pick (readMap (discrepancy P F) w) i := by
  rw [discrepancy,read_difference,read_identity,pick_sub,← read_product]

structure FrameCheck (u : Corner d) : Prop where
  frame : ∀ i, magnitude u.F i ≤ (u.b:ℚ)/2^104
  inverse : ∀ i, magnitude u.P i ≤ (u.p:ℚ)/2^32
  residual : ∀ i, magnitude (discrepancy u.P u.G) i ≤ 1/2^12
  truncation : ∀ i, magnitude (u.G-u.F) i ≤ 18/2^60

theorem FrameCheck.rounded {u : Corner d} (h : FrameCheck u) :
    RoundedFrame (readCorner u) ((u.b:ℝ)/2^104) ((u.p:ℝ)/2^32) (1/2^12) (18/2^60) := by
  refine ⟨?_,readMap u.P,readMap u.G,?_,?_,?_⟩
  · apply read_bound (by positivity)
    intro i
    simpa using (Rat.cast_le (K := ℝ)).mpr (h.frame i)
  · apply read_bound (by positivity)
    intro i
    simpa using (Rat.cast_le (K := ℝ)).mpr (h.inverse i)
  · intro w
    apply phase_bound (by positivity)
    intro i
    rw [SJSURational.residual]
    exact (row_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (show (magnitude (discrepancy u.P u.G) i:ℝ) ≤ 1/2^12 by
        simpa using (Rat.cast_le (K := ℝ)).mpr (h.residual i))
      (norm_nonneg _))
  intro w
  apply phase_bound (by positivity)
  intro i
  change |pick (readMap u.G w - readMap u.F w) i| ≤ _
  rw [pick_sub,← read_difference]
  exact (row_bound _ _ _).trans (mul_le_mul_of_nonneg_right
    (show (magnitude (u.G-u.F) i:ℝ) ≤ 18/2^60 by
        simpa using (Rat.cast_le (K := ℝ)).mpr (h.truncation i)) (norm_nonneg _))

end SJSURational
end
