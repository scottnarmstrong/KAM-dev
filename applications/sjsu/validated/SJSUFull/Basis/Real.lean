/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Check
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! Read the integer comparisons as exact inequalities over the reals. -/

public section
noncomputable section
namespace SJSUBasis

abbrev Vec (n : Nat) := Fin n → ℝ
variable {n : Nat}

@[expose] def read (a : Fin n → ℤ) : Vec n := fun i => (a i : ℝ)

@[expose] def row (a x : Vec n) := ∑ i, a i * x i

@[expose] def applyMatrix (X : Fin n → Fin n → ℤ) (x : Vec n) : Vec n :=
  fun i => row (read (X i)) x

@[expose] def bounded (x : Vec n) (r : ℝ) := ∀ i, |x i| ≤ r

theorem read_size (a : Fin n → ℤ) : (size a : ℝ) = ∑ i, |read a i| := by
  simp [size,Fin.sum_ofFn,read]

theorem read_dot (a b : Fin n → ℤ) : (dot a b : ℝ) = row (read a) (read b) := by
  simp [dot,Fin.sum_ofFn,row,read]

theorem read_all {a : Fin n → ℤ} {m : ℤ} (h : leAll a m = true) :
    bounded (read a) (m : ℝ) := by
  rw [leAll,List.all_eq_true] at h
  intro i
  have t := h (a i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [decide_eq_true_eq,Int.natCast_natAbs] at t
  unfold read
  exact_mod_cast t

structure Checked (a : Witness n) (lower : ℝ) : Prop where
  d : (0 : ℝ) < a.d
  q : (0 : ℝ) < a.q
  p : (0 : ℝ) ≤ a.p
  w : (0 : ℝ) ≤ a.w
  small : bounded (read a.dir) (a.w : ℝ)
  input : bounded (applyMatrix a.input (read a.dir)) (a.d : ℝ)
  lower_bound : lower*a.d*a.q + (∑ i, |read a.row i|)*a.w*a.p ≤
    |row (read a.row) (read a.dir)| * a.q

theorem checked {a : Witness n} {lower : ℤ} (h : test a lower = true) :
    Checked a (lower : ℝ) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hd,hq⟩,hp⟩,hw⟩,hs⟩,hi⟩,hl⟩ := h
  refine ⟨by exact_mod_cast hd,by exact_mod_cast hq,by exact_mod_cast hp,
    by exact_mod_cast hw,read_all hs,?_,?_⟩
  · intro i
    have e := read_all hi i
    simp only [read,read_dot] at e
    exact e
  rw [← read_size,← read_dot]
  rw [Int.natCast_natAbs] at hl
  exact_mod_cast hl

end SJSUBasis
end
