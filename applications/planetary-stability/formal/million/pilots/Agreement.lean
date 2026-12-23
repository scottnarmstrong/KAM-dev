/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Tabulated

/-!
# Comparing recorded samples from two numerical integrations

The direct dates use 256 steps per Julian year. The comparison dates
use 128 steps per year, starting at year 150,000. Each scalar is the
exact rational value of one recorded binary64 word. All statements in
this file concern tables. They make no claim about the error of either
integrator relative to a solution of a differential equation.
-/
@[expose] public section
namespace SS9L.Agreement
open SS9.Bands
open Recorded (take finite value Table stack)

def read (s : ByteArray) (width : Nat) : Table := fun i j ↦ take s (11*(width*i+j)) 11 0

def turn (i : Nat) (l r : Rat) : Prop :=
  if i%2 = 0 then 0 < l ∧ r < 0 else l < 0 ∧ 0 < r

instance (i : Nat) (l r : Rat) : Decidable (turn i l r) := by
  unfold turn
  split <;> infer_instance

/-- The subinterval for the direct sign change is contained in the
corresponding interval of the separate integration. Both record the
same direction. The first 1,128 changes precede the overlap. -/
def nested (r : Nat → Nat) (i : Nat) : Prop :=
  (value (r 3)).den = 1 ∧ 38400000 < value (r 0) ∧
  2 * (value (r 3) - 1) ≤ value (r 0) - 1 ∧ value (r 0) ≤ 2 * value (r 3) ∧
  turn i (value (r 4)) (value (r 5))

instance (r : Nat → Nat) (i : Nat) : Decidable (nested r i) := by
  unfold nested
  infer_instance

/-- The year and orientation recorded by the separate integer calculation. -/
def annual (r : Nat → Nat) (i : Nat) : Prop :=
  (value (r 6)).den = 1 ∧ 256 * value (r 6) < value (r 0) ∧
  value (r 0) ≤ 256 * (value (r 6) + 1) ∧
  value (r 7) = (if i%2 = 0 then -1 else 1)

instance (r : Nat → Nat) (i : Nat) : Decidable (annual r i) := by
  unfold annual
  infer_instance

def event (r : Nat → Nat) (i year stop count : Nat) : Prop :=
  every (fun k ↦ finite (r k)) 8 = true ∧
  (value (r 0)).den = 1 ∧ 0 < value (r 0) ∧ value (r 0) ≤ 256 * (stop:Rat) ∧
  turn i (value (r 1)) (value (r 2)) ∧
  (if i < 1128 then value (r 0) ≤ 38400000 ∧ r 3 = 0 ∧ r 4 = 0 ∧ r 5 = 0
   else nested r i) ∧
  (if i < count then value (r 0) ≤ 256 * (year:Rat) ∧ annual r i
   else 256 * (year:Rat) < value (r 0) ∧ r 6 = 0 ∧ r 7 = 0)

instance (r : Nat → Nat) (i y z c : Nat) : Decidable (event r i y z c) := by
  unfold event
  by_cases h : i < 1128 <;> by_cases q : i < c <;>
    simp only [h, q, ite_true, ite_false] <;> infer_instance

def ordered (r s : Nat → Nat) (i : Nat) : Prop :=
  value (r 0) < value (s 0) ∧ (i < 1128 ∨ value (r 3) < value (s 3))

instance (r s : Nat → Nat) (i : Nat) : Decidable (ordered r s i) := by
  unfold ordered
  infer_instance

structure Reversals (a : Table) (year stop count n : Nat) : Prop where
  size : 1128 ≤ count ∧ count ≤ n
  turns : ∀ i < n, event (a i) i year stop count
  order : ∀ i, i+1 < n → ordered (a i) (a (i+1)) i

def sequence (s : ByteArray) (year stop count n : Nat) : Bool :=
  let a := read s 8
  decide (s.size = 11*8*n ∧ 1128 ≤ count ∧ count ≤ n) &&
    every (fun i ↦ decide (event (a i) i year stop count)) n &&
    every (fun i ↦ decide (ordered (a i) (a (i+1)) i)) (n-1)

variable {a b : Table} {s : ByteArray} {y z c n m t p v : Nat}

theorem changed (h : sequence s y z c n = true) : Reversals (read s 8) y z c n := by
  simp only [sequence, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2,fun i hi ↦ of_decide_eq_true (every_at h.1.2 i hi),
    fun i hi ↦ of_decide_eq_true (every_at h.2 i (by omega))⟩

theorem Reversals.overlap (h : Reversals a y z c n) (i : Nat) (lo : 1128 ≤ i) (hi : i < n) :
    nested (a i) i := by
  have H := (h.turns i hi).2.2.2.2.2.1
  rwa [ite_eq_right (Nat.not_lt.mpr lo)] at H

theorem Reversals.archived (h : Reversals a y z c n) (i : Nat) (hi : i < c) :
    annual (a i) i := by
  have H := (h.turns i (Nat.lt_of_lt_of_le hi h.size.2)).2.2.2.2.2.2
  rw [ite_eq_left hi] at H
  exact H.2

/-- Position in AU and velocity in AU per Julian year. The two
tolerances are expressed in trillionths of the corresponding unit. -/
def discrepancy (r : Nat → Nat) (k : Nat) :=
  (if k < 27 then 1 else 32) * (value (r (k+1)) - value (r (k+56)))

def close (r : Nat → Nat) (k p v : Nat) : Prop :=
  let e := (if k < 27 then p else v : Nat)
  (-(e:Rat) ≤ discrepancy r k * 10^12 ∧ discrepancy r k * 10^12 ≤ (e:Rat))

instance (r : Nat → Nat) (k p v : Nat) : Decidable (close r k p v) := by
  unfold close
  infer_instance

def date (r : Nat → Nat) (i : Nat) : Prop :=
  value (r 0) = 256*(150000+5*(i:Rat)) ∧ value (r 55) = 128*(150000+5*(i:Rat))

instance (r : Nat → Nat) (i : Nat) : Decidable (date r i) := by
  unfold date
  infer_instance

def test (s : ByteArray) (start n p v : Nat) : Bool :=
  let a := read s 110
  decide (s.size = 11*110*n) &&
    every (fun i ↦ every (fun k ↦ finite (a i k)) 110 && decide (date (a i) (start+i)) &&
      every (fun k ↦ decide (close (a i) k p v)) 54) n

structure Valid (a : Table) (start n p v : Nat) : Prop where
  words : ∀ i < n, ∀ k < 110, finite (a i k) = true
  dates : ∀ i < n, date (a i) (start+i)
  bounds : ∀ i < n, ∀ k < 54, close (a i) k p v

theorem correct (h : test s t n p v = true) : Valid (read s 110) t n p v := by
  have H (i : Nat) (hi : i < n) := every_at (Bool.and_eq_true_iff.mp h).2 i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i hi ↦ every_at (H i hi).1.1,fun i hi ↦ (H i hi).1.2,
    fun i hi k hk ↦ of_decide_eq_true (every_at (H i hi).2 k hk)⟩

theorem Valid.join (l : Valid a t m p v) (r : Valid b (t+m) n p v) :
    Valid (stack a b m) t (m+n) p v := by
  constructor
  · intro i hi
    by_cases small : i < m
    · simpa only [stack,ite_eq_left small] using l.words _ small
    · simp only [stack,ite_eq_right small]
      exact r.words _ (by omega)
  · intro i hi
    by_cases small : i < m
    · simpa only [stack,ite_eq_left small] using l.dates _ small
    · simp only [stack,ite_eq_right small]
      rw [show t+i = t+m+(i-m) by omega]
      exact r.dates _ (by omega)
  · intro i hi
    by_cases small : i < m
    · simpa only [stack,ite_eq_left small] using l.bounds _ small
    · simp only [stack,ite_eq_right small]
      exact r.bounds _ (by omega)

end SS9L.Agreement
end
