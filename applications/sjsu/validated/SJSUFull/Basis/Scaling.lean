/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Control
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
One row of a frame and estimates for every row of its inverse give
an obstruction to changing the scales of its columns independently.
-/

public section
noncomputable section
namespace SJSUBasis
variable {n : Nat}

@[expose] def total (p q : Fin n → Nat) :=
  (List.ofFn fun i => p i * q i).sum

/-- Entries at one row of a physical frame, and the rows of its inverse.
The first vector of lower bounds is stored in millionths. -/
structure Readings (p q : Fin n → Nat) (y : Vec n) (v : Fin n → Vec n) : Prop where
  direct : ∀ j, (p j : ℝ) ≤ |y j| * 1000000
  back : ∀ j, (q j : ℝ) ≤ ∑ i, |v j i|

/-- Multiplication by a nonsingular diagonal matrix on the right scales
a column of the frame and divides a row of its inverse. -/
structure Scaled (y d : Vec n) (v : Fin n → Vec n) (B C : ℝ) : Prop where
  nz : ∀ j, d j ≠ 0
  direct : (∑ j, |y j * d j|) ≤ B
  back : ∀ j, (∑ i, |v j i/d j|) ≤ C
  nonnegative : 0 ≤ C

variable {p q : Fin n → Nat} {y d : Vec n} {v : Fin n → Vec n} {B C : ℝ}

theorem sum_as_real (p q : Fin n → Nat) :
    (total p q : ℝ) = ∑ i, (p i : ℝ) * (q i : ℝ) := by
  simp [total,Fin.sum_ofFn]

theorem Readings.diagonal (h : Readings p q y v) (s : Scaled y d v B C) :
    (total p q : ℝ) ≤ 1000000 * (B*C) := by
  rw [sum_as_real]
  calc
    _ ≤ ∑ j, |y j*d j| * (1000000*C) := by
      apply Finset.sum_le_sum
      intro j _
      have hv := s.back j
      simp only [abs_div] at hv
      simp only [div_eq_mul_inv,← Finset.sum_mul] at hv
      rw [← div_eq_mul_inv] at hv
      have hw := (h.back j).trans ((div_le_iff₀ (abs_pos.mpr (s.nz j))).mp hv)
      refine (mul_le_mul (h.direct j) hw (Nat.cast_nonneg _) ?_).trans ?_
      · exact mul_nonneg (abs_nonneg _) (by norm_num)
      rw [abs_mul]
      exact le_of_eq (by ring)
    _ ≤ B * (1000000*C) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right s.direct (mul_nonneg (by norm_num) s.nonnegative)
    _ = _ := by ring

theorem Readings.plain (h : Readings p q y v) (s : Scaled y (fun _ => 1) v B C)
    (j : Fin n) : (total p (fun _ => q j) : ℝ) ≤ 1000000 * (B*C) := by
  rw [sum_as_real,← Finset.sum_mul]
  have hb : (∑ i, (p i : ℝ)) ≤ B*1000000 := by
    refine (Finset.sum_le_sum fun i _ => h.direct i).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using s.direct) (by norm_num)
  have hc : (q j : ℝ) ≤ C := (h.back j).trans (by simpa using s.back j)
  refine (mul_le_mul hb hc (Nat.cast_nonneg _) ?_).trans (le_of_eq (by ring))
  exact (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).trans hb

end SJSUBasis
end
