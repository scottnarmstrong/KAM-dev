/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Domains

/-!
Test an inverse and two projections at the epoch. The inverse candidate
is found by fraction-free elimination. The verification checks the
matrix product directly. No property of pivot selection is needed.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite.Seed
open SJSURational

@[expose] def slot (i : Index) : ℕ := i.1.val*6+i.2.1.val*2+i.2.2.val

@[expose] def frame (y : Array ℤ) : Square 2 :=
  fun i j ↦ ((y[12*slot i+slot j]?.getD 0:ℤ):ℚ)/2^60

abbrev Grid := ℕ → ℕ → ℤ

@[expose] def pivot (s : ℤ × Grid) (k : ℕ) : ℤ × Grid :=
  let (d,z) := s
  let p := z k k
  (p,fun i j ↦ if i = k then z i j else (p*z i j-z i k*z k j)/d)

@[expose] def inverse (y : Array ℤ) : Square 2 :=
  let aug : Grid := fun i j ↦
    if j < 12 then y[12*i+j]?.getD 0 else if j = 12+i then 2^60 else 0
  let (d,z) := (List.range 12).foldl pivot ((1:ℤ),aug)
  fun i j ↦ (z (slot i) (12+slot j):ℚ)/d

/-- Verify a right inverse and two coordinate boxes in the same frame. -/
@[expose] def check (y : Array ℤ) (p : Point 2) (d f : Rectangle) (s : ℚ) : Bool :=
  let P := inverse y
  decide ((∀ i j, matrixMul (frame y) P i j = eye 2 i j) ∧
    (∀ i, d.bound p P i ≤ s) ∧ ∀ i, f.bound p P i ≤ s)

structure Valid (y : Array ℤ) (p : Point 2) (d f : Rectangle) (s : ℚ) : Prop where
  inverse_eq : matrixMul (frame y) (inverse y) = eye 2
  first : ∀ i, d.bound p (inverse y) i ≤ s
  second : ∀ i, f.bound p (inverse y) i ≤ s

theorem sound {y : Array ℤ} {p : Point 2} {d f : Rectangle} {s : ℚ}
    (h : check y p d f s = true) : Valid y p d f s := by
  dsimp only [check] at h
  obtain ⟨eq,a,b⟩ := of_decide_eq_true h
  exact ⟨funext fun i ↦ funext (eq i),a,b⟩

end SJSUQuadratic.Finite.Seed
end
