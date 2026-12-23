/-
Copyright (c) 2026. All rights reserved.
-/
module
public import BookRanges
public import SS9.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lifting the SS9 integer frame test

The record stores the residual against the frame rounded down at 57 bits.
We prove the row estimate for the actual frame, including the floor on
the reported extremum. The inverse proposal is arbitrary.
-/

@[expose] public section
noncomputable section
namespace SS9.Log
open Coeff

def trunc (f : Square 3) : Square 3 :=
  fun i j ↦ (⌊f i j * 2^57⌋ : ℚ) / 2^57

theorem trunc_entry (f : Square 3) (i j : Label 3) :
    |trunc f i j - f i j| ≤ 1 / 2^57 := by
  have a := Int.floor_le (f i j * 2^57)
  have b := Int.lt_floor_add_one (f i j * 2^57)
  unfold trunc
  have hp : (0:ℚ) < 2^57 := by norm_num
  have neg := sub_nonpos.mpr ((div_le_iff₀ hp).mpr a)
  rw [abs_of_nonpos neg, neg_sub, sub_le_iff_le_add, ← add_div, le_div_iff₀ hp,add_comm]
  exact b.le

theorem trunc_sum (f : Square 3) (i : Label 3) :
    magnitude (trunc f - f) i ≤ 54 / 2^57 := by
  unfold magnitude
  apply (Finset.sum_le_card_nsmul _ _ (1/2^57 : ℚ) (fun j _ ↦ trunc_entry f i j)).trans
  norm_num [Label,Fintype.card_prod,nsmul_eq_mul]

theorem product_error (p f : Square 3) (i : Label 3) :
    magnitude (matrixMul p (trunc f - f)) i ≤ magnitude p i * (54 / 2^57) := by
  simp only [magnitude, matrixMul]
  apply (Finset.sum_le_sum (fun j _ ↦ Finset.abs_sum_le_sum_abs
    (fun k ↦ p i k * (trunc f - f) k j) Finset.univ)).trans
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  simp only [abs_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (trunc_sum f k) (abs_nonneg _)

theorem discrepancy_bound (p f : Square 3) (i : Label 3) :
    magnitude (discrepancy p f) i ≤ magnitude (discrepancy p (trunc f)) i +
      magnitude p i * (54 / 2^57) := by
  refine le_trans ?_ (add_le_add_right (product_error p f i) _)
  unfold magnitude
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have split : discrepancy p f i j =
      discrepancy p (trunc f) i j + matrixMul p (trunc f - f) i j := by
    simp only [discrepancy,matrixMul,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [split]
  exact abs_add_le _ _

/-- These are row tests on the supplied rational matrices. No bound on a
true inverse is part of the input. -/
structure VertexRows (r : Block) (f p : Square 3) : Prop where
  forward : ∀ i, magnitude f i * 2^48 ≤ (r.band.forward:ℚ) + 1
  inverse : ∀ i, magnitude p i * 2^29 ≤ (r.band.inverse:ℚ)
  residual : ∀ i, magnitude (discrepancy p (trunc f)) i * 2^48 ≤ (r.band.defect:ℚ) + 1

end SS9.Log
end
end
