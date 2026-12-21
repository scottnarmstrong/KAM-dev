/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Directions
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
An integer elimination suggests two triangular factors. We check their
product over the rationals, so correctness of the elimination algorithm
is unnecessary. Compare the determinant with a cube of radius 10⁻¹⁵.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite.Seed
open SJSURational

abbrev Mat := Matrix (Fin 12) (Fin 12) ℚ

@[expose] def principal (s : ℤ × Grid) (k : ℕ) : ℤ × Grid :=
  let (d,z) := s
  (z k k,fun i j ↦ if i ≤ k ∨ j ≤ k then z i j else (z k k*z i j-z i k*z k j)/d)

@[expose] def reduced : Grid :=
  let x : Grid := fun i j ↦ directions[12*i+j]?.getD 0
  ((List.range 12).foldl principal (1,x)).2

@[expose] def lower : Mat :=
  fun i j ↦ if i < j then 0 else (reduced i j:ℚ)/reduced j j

@[expose] def upper : Mat :=
  fun i j ↦ if j < i then 0 else (reduced i j:ℚ)/
    (if i.val = 0 then 1 else (reduced (i.val-1) (i.val-1):ℚ))/10^32

@[expose] def initialMatrix : Mat :=
  fun i j ↦ ((directions[12*i.val+j.val]?.getD 0:ℤ):ℚ)/10^32

@[expose] def cell (i j : Fin 12) : ℚ := ∑ k : Fin 12, lower i k * upper k j

@[expose] def rowAgrees (i : Fin 12) := decide (∀ j : Fin 12, cell i j = initialMatrix i j)

theorem product : lower * upper = initialMatrix := by
  have hh : ∀ i : Fin 12, rowAgrees i = true := by decide +kernel
  exact Matrix.ext fun i j ↦ of_decide_eq_true (hh i) j

theorem determinant :
    3*10^45*(1/10^15:ℚ)^12 < |initialMatrix.det| := by
  have hl : lower.IsLowerTriangular := by
    intro i j h
    exact ite_eq_left (show i < j from h)
  have hu : upper.IsUpperTriangular := by
    intro i j h
    exact ite_eq_left (show j < i from h)
  rw [← product,Matrix.det_mul,Matrix.det_of_isLowerTriangular _ hl,
    Matrix.det_of_isUpperTriangular hu]
  decide +kernel

@[expose] def number : Index ≃ Fin 12 where
  toFun i := ⟨slot i,by unfold slot; omega⟩
  invFun j := (⟨j.val/6,by omega⟩,⟨j.val%6/2,by omega⟩,⟨j.val%2,by omega⟩)
  left_inv := by
    unfold Function.LeftInverse
    decide +kernel
  right_inv := by
    unfold Function.RightInverse Function.LeftInverse
    decide +kernel

theorem shapeDet :
    3*10^45*(1/10^15:ℚ)^12 < |Matrix.det (Matrix.of shape)| := by
  change _ < |(initialMatrix.submatrix number number).det|
  rw [Matrix.det_submatrix_equiv_self]
  exact determinant

end SJSUQuadratic.Finite.Seed
end
