/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.LogOrder
public import Init.Data.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exact tests on the numerical table

Each row holds 25 years of reported extrema. Integers and rationals
decode the finite binary64 entries. No assertion relates a reported
extremum to a solution of a differential equation.
-/
@[expose] public section
namespace SS9L.Recorded
open SS9.Bands

/-- Eleven base-64 digits, most significant first. Invalid input
places the result outside the range of finite encodings. -/
def take (b : ByteArray) : Nat → Nat → Nat → Nat
  | _, 0, v => v
  | i, n+1, v =>
    if h : i < b.size then
      let x := (b[i]-48).toNat
      if x < 64 then take b (i+1) n (64*v+x) else 2^64
    else 2^64

def exponent (a : Nat) := (a / 2^52) % 2048

def finite (a : Nat) : Bool := decide (a < 2^64 ∧ exponent a < 2047)

def value (a : Nat) : Rat :=
  let e := exponent a
  let m : Nat := a % 2^52 + (if e = 0 then 0 else 2^52)
  let x : Rat := if e ≥ 1075 then (m:Rat) * 2^(e-1075)
           else (m:Rat) / 2^(1075-max 1 e)
  if a < 2^63 then x else -x

abbrev Table := Nat → Nat → Nat

def read (s : ByteArray) : Table := fun i j ↦ take s (11*(298*i+j)) 11 0

def lower (r : Nat → Nat) (k : Nat) := value (r (2+k))
def upper (r : Nat → Nat) (k : Nat) := value (r (76+k))

def ends (i : Nat) (x : Rat) : Prop :=
  x.den = 1 ∧ ((i = 0 ∧ x = 0) ∨ (6400:Rat)*i < x) ∧ x ≤ (6400:Rat)*(i+1)

instance (i : Nat) (x : Rat) : Decidable (ends i x) := by unfold ends; infer_instance

/-- The order is 45 squared distances, nine relative inverse axes,
nine squared eccentricities, nine vertical angular momenta, the
difference of squared radii and the maximum scaled speed component. -/
def limits (k : Nat) (a b : Rat) : Prop :=
  if k < 45 then (low k:Rat)^2 < a*10^12 ∧ b*10^12 < (high k:Rat)^2
  else if k < 54 then 98/100 ≤ a ∧ b ≤ 102/100
  else if k < 63 then 0 ≤ a ∧ b < 1
  else if k < 72 then 0 < a
  else if k = 72 then True
  else 0 ≤ a ∧ b < 1

instance (k : Nat) (a b : Rat) : Decidable (limits k a b) := by
  unfold limits
  split_ifs <;> infer_instance

def bound (r : Nat → Nat) (i k : Nat) : Prop :=
  lower r k ≤ upper r k ∧ limits k (lower r k) (upper r k) ∧
  ends i (value (r (150+k))) ∧ ends i (value (r (224+k)))

instance (r : Nat → Nat) (i k : Nat) : Decidable (bound r i k) := by
  unfold bound
  infer_instance

def clock (r : Nat → Nat) (i : Nat) : Prop :=
  value (r 0) = (6400:Rat)*(i+1) ∧ (value (r 1)).den = 1 ∧ 0 ≤ value (r 1) ∧ value (r 1) ≤ 6400

instance (r : Nat → Nat) (i : Nat) : Decidable (clock r i) := by
  unfold clock
  infer_instance

def row (r : Nat → Nat) (i : Nat) : Bool :=
  every (fun k ↦ finite (r k)) 298 && decide (clock r i) &&
    every (fun k ↦ decide (bound r i k)) 74

def test (s : ByteArray) (start n : Nat) : Bool :=
  decide (s.size = 11*298*n) &&
    every (fun i ↦ row (read s i) (start+i)) n

structure Valid (a : Table) (start n : Nat) : Prop where
  words : ∀ i < n, ∀ k < 298, finite (a i k) = true
  dates : ∀ i < n, clock (a i) (start+i)
  bounds : ∀ i < n, ∀ k < 74, bound (a i) (start+i) k

variable {a b : Table} {s : ByteArray} {t m n : Nat}

theorem checked (h : test s t n = true) : Valid (read s) t n := by
  have H (i : Nat) (hi : i < n) := every_at (Bool.and_eq_true_iff.mp h).2 i hi
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i hi ↦ every_at (H i hi).1.1,fun i hi ↦ (H i hi).1.2,
    fun i hi k hk ↦ of_decide_eq_true (every_at (H i hi).2 k hk)⟩

def stack (a b : Table) (m : Nat) : Table :=
  fun i ↦ if i < m then a i else b (i-m)

theorem Valid.join (l : Valid a t m) (r : Valid b (t+m) n) :
    Valid (stack a b m) t (m+n) := by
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
      rw [show t+i = t+m+(i-m) by omega]
      exact r.bounds _ (by omega)

theorem Valid.distance (h : Valid a t n) (i k : Nat) (hi : i < n) (hk : k < 45) :
    (low k:Rat)^2 < lower (a i) k * 10^12 ∧ upper (a i) k * 10^12 < (high k:Rat)^2 := by
  simpa only [limits,ite_eq_left hk] using (h.bounds i hi k (by omega)).2.1

theorem Valid.axis (h : Valid a t n) (i k : Nat) (hi : i < n) (hk : k < 9) :
    98/100 ≤ lower (a i) (45+k) ∧ upper (a i) (45+k) ≤ 102/100 := by
  have L : ¬45+k < 45 := by omega
  have U : 45+k < 54 := by omega
  simpa only [limits,ite_eq_right L,ite_eq_left U] using (h.bounds i hi (45+k) (by omega)).2.1


/-- Sum of the reported integer counts in column one. -/
def changes (a : Table) : Nat → Nat
  | 0 => 0
  | k+1 => changes a k + (value (a k 1)).num.toNat

theorem changes_congr (e : ∀ i < m, a i = b i) : changes a m = changes b m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [changes, changes, ih fun i hi ↦ e i (by omega), e k (by omega)]

theorem changes_join (a b : Table) (m n : Nat) :
    changes (stack a b m) (m+n) = changes a m + changes b n := by
  induction n with
  | zero =>
    simp only [changes, Nat.add_zero]
    exact changes_congr fun i hi ↦ by simp only [stack,ite_eq_left hi]
  | succ k ih =>
    rw [← Nat.add_assoc,changes,ih,changes,Nat.add_assoc]
    simp only [stack,ite_eq_right (show ¬m+k < m by omega),Nat.add_sub_cancel_left]

structure Summary (a : Table) (start n c : Nat) : Prop extends Valid a start n where
  total : changes a n = c

def check (x : ByteArray) (start n c : Nat) : Bool :=
  test x start n && decide (changes (read x) n = c)

theorem correct {c : Nat} (h : check s t n c = true) : Summary (read s) t n c :=
  ⟨checked (Bool.and_eq_true_iff.mp h).1, of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩

theorem Summary.join {c d : Nat} (l : Summary a t m c) (r : Summary b (t+m) n d) :
    Summary (stack a b m) t (m+n) (c+d) := by
  refine ⟨l.toValid.join r.toValid,?_⟩
  rw [changes_join,l.total,r.total]

end SS9L.Recorded
end
