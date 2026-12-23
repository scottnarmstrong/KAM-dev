/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Tabulated
public import SS9L.SizeRead

/-!
# The survey beginning at year 150,000

Each row holds the reported extrema from two numerical tables over
25 years. We test the dates and the margins in the recorded numbers.
These tests do not give any upper bound on the error of the integrator.
-/
@[expose] public section
namespace SS9L.Survey
open SS9.Bands
open Recorded (take finite value Table stack changes changes_join)

def read (s : ByteArray) : Table := fun i j ↦ take s (11*(273*i+j)) 11 0

def lower (r : Nat → Nat) (k : Nat) := -value (r (2+k))
def upper (r : Nat → Nat) (k : Nat) := value (r (130+k))

def ends (i : Nat) (x : Rat) : Prop :=
  x.den = 1 ∧ ((i = 0 ∧ x = 19200000) ∨ (3200:Rat)*(6000+i) < x) ∧
  x ≤ (3200:Rat)*(6001+i)

instance (i : Nat) (x : Rat) : Decidable (ends i x) := by unfold ends; infer_instance

/-- Distances in AU, Jacobi semimajor axes in AU, Jacobi eccentricities,
and the signed difference of the squared radii of Pluto and Neptune. -/
def limits (k : Nat) (a b : Rat) : Prop :=
  if k < 45 then (low k:Rat)+5000 < a*10^6 ∧ b*10^6+5000 < (high k:Rat)
  else if k < 54 then
    98 * (AxisRead.reference (k-45):Rat) ≤ a*100000 ∧
    b*100000 ≤ 102 * (AxisRead.reference (k-45):Rat)
  else if k < 63 then 0 ≤ a ∧ b < 1/2
  else True

instance (k : Nat) (a b : Rat) : Decidable (limits k a b) := by
  unfold limits
  split
  · infer_instance
  split
  · infer_instance
  split <;> infer_instance

def bound (r : Nat → Nat) (i k : Nat) : Prop :=
  lower r k ≤ upper r k ∧ limits k (lower r k) (upper r k) ∧
  ends i (value (r (66+k))) ∧ ends i (value (r (194+k)))

instance (r : Nat → Nat) (i k : Nat) : Decidable (bound r i k) := by
  unfold bound
  infer_instance

/-- Leave room for a factor of two on the forward norm and 20 percent
on the inverse norm. The cap for the proposed inverse includes a reserve
of 5,000 for the verified bound on the actual inverse. -/
def room (r : Nat → Nat) : Prop :=
  0 < value (r 259) ∧ 2 * value (r 259) ≤ 22/10 ∧
  0 < value (r 260) ∧ 6 * value (r 260) ≤ 5 * 649995000

instance (r : Nat → Nat) : Decidable (room r) := by unfold room; infer_instance

def clock (r : Nat → Nat) (i : Nat) : Prop :=
  value (r 0) = (3200:Rat)*(6001+i) ∧ value (r 258) = value (r 0) ∧
  (value (r 1)).den = 1 ∧ 0 ≤ value (r 1) ∧ value (r 1) ≤ 3200 ∧
  27/100 < -value (r 261) ∧ 14/100 < -value (r 262) ∧
  0 < value (r 263) ∧ value (r 263) < 52 ∧
  0 < value (r 264) ∧ value (r 264) < 1 ∧
  13 < -value (r 265) ∧ room r ∧
  every (fun k ↦ decide (ends i (value (r (266+k))))) 7 = true

instance (r : Nat → Nat) (i : Nat) : Decidable (clock r i) := by
  unfold clock
  infer_instance
def row (r : Nat → Nat) (i : Nat) : Bool :=
  every (fun k ↦ finite (r k)) 273 && decide (clock r i) &&
    every (fun k ↦ decide (bound r i k)) 64

def test (s : ByteArray) (start n : Nat) : Bool :=
  decide (s.size = 11*273*n) &&
    every (fun i ↦ row (read s i) (start+i)) n

structure Valid (a : Table) (start n : Nat) : Prop where
  words : ∀ i < n, ∀ k < 273, finite (a i k) = true
  dates : ∀ i < n, clock (a i) (start+i)
  bounds : ∀ i < n, ∀ k < 64, bound (a i) (start+i) k

variable {a b : Table} {s : ByteArray} {t m n : Nat}

theorem checked (h : test s t n = true) : Valid (read s) t n := by
  have H (i : Nat) (hi : i < n) := every_at (Bool.and_eq_true_iff.mp h).2 i hi
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i hi ↦ every_at (H i hi).1.1,fun i hi ↦ (H i hi).1.2,
    fun i hi k hk ↦ of_decide_eq_true (every_at (H i hi).2 k hk)⟩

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
    (low k:Rat)+5000 < lower (a i) k * 10^6 ∧
    upper (a i) k * 10^6+5000 < (high k:Rat) := by
  simpa only [limits,ite_eq_left hk] using (h.bounds i hi k (by omega)).2.1

theorem Valid.axis (h : Valid a t n) (i k : Nat) (hi : i < n) (hk : k < 9) :
    98 * (AxisRead.reference k:Rat) ≤ lower (a i) (45+k) * 100000 ∧
    upper (a i) (45+k) * 100000 ≤ 102 * (AxisRead.reference k:Rat) := by
  have L : ¬45+k < 45 := by omega
  have U : 45+k < 54 := by omega
  simpa only [limits,ite_eq_right L,ite_eq_left U,Nat.add_sub_cancel_left] using
    (h.bounds i hi (45+k) (by omega)).2.1

theorem Valid.frame (h : Valid a t n) (i : Nat) (hi : i < n) : room (a i) :=
  (h.dates i hi).2.2.2.2.2.2.2.2.2.2.2.2.1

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

end SS9L.Survey
end
