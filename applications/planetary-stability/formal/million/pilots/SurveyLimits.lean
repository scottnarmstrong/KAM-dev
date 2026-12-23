/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SurveyRecord

/-!
# Measure the extra inverse allowance separately

The arithmetic checker bounds the proposed inverse by 649,995,000.
The stronger test in Survey.room asks what would happen if the
reported norm were increased by 20 percent. Here both questions
are checked on the same recorded inputs. The result also counts
the 25-year rows that fail the stronger test.
-/
@[expose] public section
namespace SS9L.MeasuredSurvey
open SS9.Bands
open Recorded (finite value Table stack changes changes_join)
open Survey (read lower upper ends limits bound room)

/-- The forward norm retains the factor-of-two test. The additional
parameter is an integer upper bound for the largest reported inverse. -/
def mark (r : Nat → Nat) (i cap peak : Nat) : Prop :=
  value (r 0) = (3200:Rat)*(6001+i) ∧ value (r 258) = value (r 0) ∧
  (value (r 1)).den = 1 ∧ 0 ≤ value (r 1) ∧ value (r 1) ≤ 3200 ∧
  27/100 < -value (r 261) ∧ 14/100 < -value (r 262) ∧
  0 < value (r 263) ∧ value (r 263) < 52 ∧
  0 < value (r 264) ∧ value (r 264) < 1 ∧ 13 < -value (r 265) ∧
  every (fun k ↦ decide (ends i (value (r (266+k))))) 7 = true ∧
  (i = peak → (cap:Rat) - 1 < value (r 260)) ∧
  0 < value (r 259) ∧ 2 * value (r 259) ≤ 22/10 ∧
  0 < value (r 260) ∧ value (r 260) ≤ cap ∧ cap ≤ 649995000

instance (r : Nat → Nat) (i cap peak : Nat) : Decidable (mark r i cap peak) := by
  unfold mark
  infer_instance

def misses (a : Table) : Nat → Nat
  | 0 => 0
  | k+1 => misses a k + if room (a k) then 0 else 1

def row (r : Nat → Nat) (i cap peak : Nat) : Bool :=
  every (fun k ↦ finite (r k)) 273 && decide (mark r i cap peak) &&
    every (fun k ↦ decide (bound r i k)) 64

def check (x : ByteArray) (start n c cap peak missed : Nat) : Bool :=
  decide (x.size = 11*273*n) &&
  every (fun i ↦ row (read x i) (start+i) cap peak) n &&
  decide (changes (read x) n = c ∧ misses (read x) n = missed)

structure Summary (a : Table) (start n c cap peak missed : Nat) : Prop where
  words : ∀ i < n, ∀ k < 273, finite (a i k) = true
  dates : ∀ i < n, mark (a i) (start+i) cap peak
  bounds : ∀ i < n, ∀ k < 64, bound (a i) (start+i) k
  total : changes a n = c
  tests : misses a n = missed

variable {a b : Table} {s : ByteArray} {t m n c d cap peak j l : Nat}

theorem correct (h : check s t n c cap peak j = true) :
    Summary (read s) t n c cap peak j := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have H (i : Nat) (hi : i < n) := every_at h.1.2 i hi
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i hi ↦ every_at (H i hi).1.1,fun i hi ↦ (H i hi).1.2,
    fun i hi k hk ↦ of_decide_eq_true (every_at (H i hi).2 k hk),h.2.1,h.2.2⟩

theorem misses_congr (e : ∀ i < m, a i = b i) : misses a m = misses b m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [misses, misses, ih fun i hi ↦ e i (by omega), e k (by omega)]

theorem misses_join (a b : Table) (m n : Nat) :
    misses (stack a b m) (m+n) = misses a m + misses b n := by
  induction n with
  | zero =>
    simp only [misses,Nat.add_zero]
    exact misses_congr fun i hi ↦ by simp only [stack,ite_eq_left hi]
  | succ k ih =>
    rw [← Nat.add_assoc,misses,ih,misses,Nat.add_assoc]
    simp only [stack,ite_eq_right (show ¬m+k < m by omega),Nat.add_sub_cancel_left]

theorem Summary.join (x : Summary a t m c cap peak j)
    (y : Summary b (t+m) n d cap peak l) :
    Summary (stack a b m) t (m+n) (c+d) cap peak (j+l) := by
  constructor
  · intro i hi
    by_cases small : i < m
    · simpa only [stack,ite_eq_left small] using x.words _ small
    · simp only [stack,ite_eq_right small]
      exact y.words _ (by omega)
  · intro i hi
    by_cases small : i < m
    · simpa only [stack,ite_eq_left small] using x.dates _ small
    · simp only [stack,ite_eq_right small]
      rw [show t+i = t+m+(i-m) by omega]
      exact y.dates _ (by omega)
  · intro i hi
    by_cases small : i < m
    · simpa only [stack,ite_eq_left small] using x.bounds _ small
    · simp only [stack,ite_eq_right small]
      rw [show t+i = t+m+(i-m) by omega]
      exact y.bounds _ (by omega)
  · rw [changes_join,x.total,y.total]
  · rw [misses_join,x.tests,y.tests]

theorem Summary.frame (h : Summary a t n c cap peak j) (i : Nat) (hi : i < n) :
    0 < value (a i 259) ∧ 2 * value (a i 259) ≤ 22/10 ∧
    0 < value (a i 260) ∧ value (a i 260) ≤ cap ∧ cap ≤ 649995000 :=
  (h.dates i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem Summary.maximum (h : Summary a 0 n c cap peak j) (hp : peak < n) :
    (cap:Rat) - 1 < value (a peak 260) :=
  (h.dates peak hp).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.zero_add _)

theorem Summary.distance (h : Summary a t n c cap peak j) (i k : Nat) (hi : i < n) (hk : k < 45) :
    (low k:Rat)+5000 < lower (a i) k * 10^6 ∧
    upper (a i) k * 10^6+5000 < (high k:Rat) := by
  simpa only [limits,ite_eq_left hk] using (h.bounds i hi k (by omega)).2.1

theorem Summary.axis (h : Summary a t n c cap peak j) (i k : Nat) (hi : i < n) (hk : k < 9) :
    98 * (AxisRead.reference k:Rat) ≤ lower (a i) (45+k) * 100000 ∧
    upper (a i) (45+k) * 100000 ≤ 102 * (AxisRead.reference k:Rat) := by
  have L : ¬45+k < 45 := by omega
  have U : 45+k < 54 := by omega
  simpa only [limits,ite_eq_right L,ite_eq_left U,Nat.add_sub_cancel_left] using
    (h.bounds i hi (45+k) (by omega)).2.1

end SS9L.MeasuredSurvey
end
