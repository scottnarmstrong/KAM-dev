/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
A bound on the product of two uniform operator bounds. The row identity
and the deviation in the chart encode the part of the proof which depends
on the differential equation.
-/

public section
noncomputable section
namespace SJSUBasis
variable {n : Nat}

structure Operator (Y : Vec n → Vec n) (B : ℝ) : Prop where
  nonnegative : 0 ≤ B
  bound : ∀ x r, 0 ≤ r → bounded x r → bounded (Y x) (B*r)

@[expose] def Factors (U : Vec n → Vec n) (B C : ℝ) :=
  ∃ Y V, Operator Y B ∧ Operator V C ∧ ∀ x, U x = Y (V x)

/-- A common physical flow U carries the columns from s to t. Uniform operator
bounds over the whole family control one such factorization. -/
theorem carried {ι : Type*} {U : Vec n → Vec n} {B C : ℝ} {s t : ι}
    {Y V : ι → Vec n → Vec n}
    (hy : ∀ i, Operator (Y i) B) (hv : ∀ i, Operator (V i) C)
    (hi : ∀ x, Y s (V s x) = x) (hu : ∀ x, U (Y s x) = Y t x) :
    Factors U B C := by
  refine ⟨Y t,V s,hy t,hv s,?_⟩
  intro x
  exact (congrArg U (hi x)).symm.trans (hu (V s x))

@[expose] def Transport (a : Witness n) (U : Vec n → Vec n) :=
  ∃ M : Vec n → Vec n,
    (∀ x, U (applyMatrix a.input x) a.target = row (read a.row) (M x)) ∧
    ∀ x r, 0 ≤ r → bounded x r → ∀ i, |x i-M x i| * a.q ≤ r*a.p

theorem difference {z x y : Vec n} {q p : ℝ} (hq : 0 ≤ q)
    (h : ∀ i, |x i-y i| * q ≤ p) :
    |row z x-row z y| * q ≤ (∑ i, |z i|)*p := by
  simp only [row,← Finset.sum_sub_distrib,← mul_sub]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hq).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem triangle (u v : ℝ) : |u| ≤ |u-v| + |v| := by
  simpa only [sub_add_cancel] using abs_add_le (u-v) v

variable {a : Witness n} {U : Vec n → Vec n} {B C L : ℝ}

theorem upper (h : Factors U B C) (x : Vec n) (r : ℝ) (hr : 0 ≤ r)
    (hx : bounded x r) : bounded (U x) (B*C*r) := by
  obtain ⟨Y,V,hY,hV,hu⟩ := h
  rw [hu,mul_assoc]
  exact hY.bound _ _ (mul_nonneg hV.nonnegative hr) (hV.bound _ _ hr hx)

theorem obstruction (hc : Checked a L) (ht : Transport a U) (hf : Factors U B C) :
    L ≤ B*C := by
  obtain ⟨M,act,err⟩ := ht
  have move := upper hf _ _ hc.d.le hc.input a.target
  rw [act] at move
  have d := difference (z := read a.row) hc.q.le (err _ _ hc.w hc.small)
  have f := (mul_le_mul_of_nonneg_right
    (triangle (row (read a.row) (read a.dir)) (row (read a.row) (M (read a.dir))))
    hc.q.le)
  rw [add_mul] at f
  have bound := hc.lower_bound.trans (f.trans (add_le_add d
    (mul_le_mul_of_nonneg_right move hc.q.le)))
  rw [← mul_assoc,add_comm] at bound
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right
    (le_of_add_le_add_left bound) hc.q) hc.d

theorem lower {k : ℤ} (hc : test a k = true) (ht : Transport a U)
    (hf : Factors U B C) : (k : ℝ) ≤ B*C :=
  obstruction (checked hc) ht hf

end SJSUBasis
end
