/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Directions.Elimination
import Mathlib.Algebra.BigOperators.Fin

/-!
Verification of the signed determinant by two triangular matrices.
The kernel only needs integer dot products and diagonal products.
-/

public section
namespace SJSUDirections

abbrev Axis := Fin 12
abbrev SquareI := Matrix Axis Axis ℤ

@[expose] def square (a : Array Int) : SquareI := Matrix.of fun i j =>
  SJSUTaylor.atI a (12*i.val+j.val)

@[expose] def product (a b : SquareI) : SquareI := Matrix.of fun i j =>
  (List.ofFn fun k => a i k * b k j).sum

@[expose] def diagonalProduct (x : SquareI) := (List.ofFn fun i => x i i).prod

theorem product_eq (a b : SquareI) : product a b = a * b := by
  ext i j
  rw [Matrix.mul_apply,product,Matrix.of_apply]
  exact Fin.sum_ofFn _

theorem diagonal_eq (a : SquareI) : diagonalProduct a = ∏ i, a i i := Fin.prod_ofFn _

@[expose] def lower := square eliminator
@[expose] def displacement := square coefficients
@[expose] def upper := product lower displacement

@[expose] def triangular (M : SquareI) : Bool :=
  (List.finRange 12).all fun i => (List.finRange 12).all fun j => decide (i < j → M i j = 0)

theorem triangular_pass {M : SquareI} (h : triangular M = true) :
    ∀ i j, i < j → M i j = 0 := by
  intro i j
  have h₁ := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_finRange j))

theorem lower_ok : lower.IsLowerTriangular := by
  have t : triangular lower = true := by decide +kernel
  exact fun _ _ h => triangular_pass t _ _ h

theorem upper_of_check (M : SquareI) (t : triangular M.transpose = true) :
    M.IsUpperTriangular := fun i j h => triangular_pass t j i h

theorem upper_ok : upper.IsUpperTriangular := upper_of_check upper (by decide +kernel)

theorem lower_nonzero : diagonalProduct lower ≠ 0 := by decide +kernel

theorem diagonal_check : diagonalProduct upper = diagonalProduct lower * signedDet := by
  decide +kernel

theorem determinant : displacement.det = signedDet := by
  have hl : lower.det = diagonalProduct lower :=
    (Matrix.det_of_isLowerTriangular lower lower_ok).trans (diagonal_eq lower).symm
  have hu : upper.det = diagonalProduct upper :=
    (Matrix.det_of_isUpperTriangular upper_ok).trans (diagonal_eq upper).symm
  rw [diagonal_check,upper,product_eq,Matrix.det_mul,hl] at hu
  exact mul_left_cancel₀ lower_nonzero hu

theorem ratio :
    111789 * 10^42 * 2^1200 < signedDet.natAbs * 10^252 ∧
    signedDet.natAbs * 10^252 < 111790 * 10^42 * 2^1200 := by decide +kernel

end SJSUDirections
