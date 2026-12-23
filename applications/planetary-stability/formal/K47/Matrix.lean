/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from KAM-dev at a5e39faadf1ac4d2cbb800853d2f1e0931060d0a for the spatial five-body problem.
-/
module
public import K47.Columns
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Infinity norm tests for the frame and its proposed inverse. -/
@[expose] public section
noncomputable section
namespace K47.Coeff
open K47

abbrev Point (d : ℕ) := Label d → ℚ
abbrev Square (d : ℕ) := Label d → Point d

structure Corner (d : ℕ) where
  z : Point d
  F : Square d
  P : Square d
  error : ℚ

variable {d : ℕ}

def readPoint (z : Point d) : State d :=
  (fun i a ↦ z (0,i,a),fun i a ↦ z (1,i,a))

theorem read_pick (z : Point d) (i : Label d) : pick (readPoint z) i = (z i : ℝ) := by
  obtain ⟨b,i,a⟩ := i
  fin_cases b <;> rfl

def byColumn (F : Square d) (j : Label d) : Point d := fun i ↦ F i j
def readMap (F : Square d) :=
  columnsMap fun j ↦ readPoint (byColumn F j)

def magnitude (F : Square d) (i : Label d) := ∑ j : Label d, |F i j|
def matrixMul (P F : Square d) : Square d := fun i j ↦ ∑ k : Label d, P i k * F k j
def eye (d : ℕ) : Square d := fun i j ↦ if i = j then 1 else 0
def discrepancy (P F : Square d) := eye d - matrixMul P F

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

/-- The proposed inverse acts directly on the stored frame. -/
structure FrameTest (u : Corner d) (B C : ℚ) : Prop where
  small : u.error < 1
  positive : 0 ≤ u.error
  frame : ∀ i, magnitude u.F i ≤ B
  inverse : ∀ i, magnitude u.P i ≤ C * (1-u.error)
  defect : ∀ i, magnitude (discrepancy u.P u.F) i ≤ u.error

namespace FrameTest
variable {u : Corner d} {B C : ℚ} (h : FrameTest u B C)
include h

theorem valid : InverseCheck (readMap u.F) (readMap u.P) u.error := by
  have e : 0 ≤ (u.error:ℝ) := by exact_mod_cast h.positive
  refine ⟨by exact_mod_cast h.small, fun x ↦ phase_bound (mul_nonneg e (norm_nonneg x)) ?_⟩
  intro i
  rw [residual]
  exact (row_bound _ _ _).trans
    (mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).mpr (h.defect i)) (norm_nonneg _))

/-- The vertex is defined only after proving the finite inverse check. -/
def vertex : Vertex (Configuration d) :=
  Vertex.ofCheck (readPoint u.z) h.valid

theorem bounded {p : Budget} (hp : p.Admissible) (b : (B:ℝ) = p.B) (c : (C:ℝ) = p.C) :
    h.vertex.Bounded p := by
  have small := sub_pos.mpr h.valid.small
  apply Vertex.bounded_of_check (c := p.C * (1-u.error)) _ h.valid
  · apply read_bound hp.b
    intro i
    exact ((Rat.cast_le (K := ℝ)).mpr (h.frame i)).trans_eq b
  · apply read_bound (mul_nonneg hp.c small.le)
    intro i
    rw [← c]
    simpa using (Rat.cast_le (K := ℝ)).mpr (h.inverse i)
  · exact (div_le_iff₀ small).mpr le_rfl
end FrameTest

end K47.Coeff
end
end
