/-
Copyright (c) 2026. All rights reserved.
-/
module
public import YearData
public import Tabulated
import Mathlib.Tactic.NormNum

/-!
# A finite table of Neptune and Pluto data

Each annual line consists of a tick number followed by the two
three-component positions and the two velocities divided by 32.
All entries are the original binary64 words interpreted as rationals.
One extra row is shared by consecutive blocks.
-/
@[expose] public section
namespace SS9L.Census
open SS9.Bands
open Recorded (Table stack value take finite)

def read (n : ℕ) (left middle right : ByteArray) : Table := fun i j ↦
  if i = 0 then take left (11*j) 11 0
  else if i = n then take right (11*j) 11 0
  else take middle (11*(13*(i-1)+j)) 11 0

def observation (r : ℕ → ℕ) : Reading :=
  let dot (i j : ℕ) := value (r i)*value (r j) + value (r (i+1))*value (r (j+1)) +
    value (r (i+2))*value (r (j+2))
  ⟨dot 4 4 - dot 1 1, 64 * (dot 4 10 - dot 1 7)⟩

def score (y : ℕ) (p q : Reading) : ℕ :=
  if y = 575130 then 2 else if decide (p.z < 0) = decide (q.z < 0) then 0 else 1

def num (a : Table) (k i : ℕ) : ℕ :=
  score (k+i) (observation (a i)) (observation (a (i+1)))

def counted (a : Table) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => counted a k m + num a k m

def entry (a : Table) (k i : ℕ) : Prop :=
  Allowed (observation (a i)) (observation (a (i+1))) (num a k i)

instance (a : Table) (k i : ℕ) : Decidable (entry a k i) := by
  unfold entry
  infer_instance

def clock (r : ℕ → ℕ) (i : ℕ) : Bool :=
  every (fun j ↦ finite (r j)) 13 && decide (value (r 0) = 256*(i:Rat))

def evaluate (a : Table) (k m s : ℕ) : Bool :=
  every (fun i ↦ clock (a i) (k+i)) (m+1) &&
  every (fun i ↦ decide (entry a k i)) m &&
  decide (0 < m ∧ counted a k m = s)

structure Verified (a : Table) (k m s : ℕ) : Prop where
  positive : 0 < m
  times : ∀ i ≤ m, clock (a i) (k+i) = true
  passes : ∀ i < m, entry a k i
  number : counted a k m = s

variable {a b : Table} {k m n s t i : ℕ}

theorem correct (check : evaluate a k m s = true) : Verified a k m s := by
  simp only [evaluate,Bool.and_eq_true,decide_eq_true_eq] at check
  exact ⟨check.2.1,fun i hi ↦ every_at check.1.1 i (by omega),
    fun i hi ↦ of_decide_eq_true (every_at check.1.2 i hi),check.2.2⟩

theorem left_at (mid : a m = b 0) (h : i ≤ m) : stack a b m i = a i := by
  rcases h.lt_or_eq with h|rfl
  · exact ite_eq_left h
  · simp only [stack,lt_self_iff_false,ite_false,Nat.sub_self,mid]

theorem right_at (a b : Table) (m i : ℕ) : stack a b m (m+i) = b i := by
  simp only [stack,ite_eq_right (show ¬m+i < m by omega),Nat.add_sub_cancel_left]

theorem first_sum (mid : a m = b 0) (h : i ≤ m) :
    counted (stack a b m) k i = counted a k i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [counted,ih (by omega),counted]
    simp only [num,left_at mid h,left_at mid (show i ≤ m by omega)]

theorem full_sum (mid : a m = b 0) (k n : ℕ) :
    counted (stack a b m) k (m+n) = counted a k m + counted b (k+m) n := by
  induction n with
  | zero => rw [counted,Nat.add_zero,Nat.add_zero]; exact first_sum mid le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc,counted,ih,counted,Nat.add_assoc]
    simp only [num,Nat.add_assoc,right_at]

theorem Verified.join (l : Verified a k m s) (r : Verified b (k+m) n t) (mid : a m = b 0) :
    Verified (stack a b m) k (m+n) (s+t) := by
  refine ⟨by have := l.positive; omega,?_,?_,?_⟩
  · intro j hj
    by_cases small : j ≤ m
    · rw [left_at mid small]
      exact l.times _ small
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
      rw [right_at,← Nat.add_assoc]
      exact r.times _ (by omega)
  · intro j hj
    by_cases small : j < m
    · have R := l.passes _ small
      simpa only [entry,num,left_at mid small.le,left_at mid (show j+1 ≤ m by omega)] using R
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
      have R := r.passes i (by omega)
      simpa only [entry,num,Nat.add_assoc,right_at] using R
  · rw [full_sum mid,l.number,r.number]

noncomputable section
open Set Two
open SS9 SS9.Bands SS9.Edge SS9.ExtendedAxis

variable {f v w : ℝ → ℝ}

/-- The entries need only approximate two scalars at each date.
Between dates the argument uses the differential equations. -/
theorem Verified.transfer (H : Verified a 0 m s)
    (shape : ∀ i : ℕ, i < m → Bend f v w i (i+1) ∧ Bend.Upper f w i (i+1))
    (near : ∀ i : ℕ, i ≤ m → Matches (observation (a i)) (f i) (v i)) :
    Count f v 0 m s := by
  have one (i : ℕ) (hi : i < m) : Count f v i (↑(i+1:ℕ)) (num a 0 i) := by
    have q := near (i+1) hi
    rw [Nat.cast_add,Nat.cast_one] at q ⊢
    exact resolve (shape i hi).1 (shape i hi).2 (near i hi.le) q (H.passes i hi)
  have so_far (k : ℕ) (pos : 0 < k) (cap : k ≤ m) : Count f v 0 k (counted a 0 k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [counted]
      by_cases h : k = 0
      · subst k
        simpa only [Nat.cast_zero,counted,Nat.zero_add] using one 0 cap
      · exact (ih (by omega) (by omega)).join (one k cap) (Nat.cast_nonneg k)
          (Nat.cast_le.mpr (by omega))
  rw [← H.number]
  exact so_far m H.positive le_rfl

theorem Verified.physical (H : Verified a 0 m s) {u : ℝ → State 3}
    (ode : Follows acceleration u 0 m)
    (safe : ∀ t ∈ Icc (0:ℝ) m, InBands (u t).1)
    (axes : ∀ t ∈ Icc (0:ℝ) m, Within (u t))
    (near : ∀ i : ℕ, i ≤ m → Matches (observation (a i)) (radial u i) (radialSpeed u i)) :
    Count (radial u) (radialSpeed u) 0 m s := by
  refine H.transfer (w := radialBend u) ?_ near
  intro i hi
  have P := Nat.cast_nonneg (α := ℝ) i
  have Q : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have S := Icc_subset_Icc (le_rfl (a := (0:ℝ))) Q
  refine ⟨curvature P (ode.restrict Q) (fun t h ↦ safe t (S h))
    (fun t h ↦ axes t (S h)),?_⟩
  intro x hx close
  have c := Icc_subset_Icc P Q (Ioo_subset_Icc_self hx)
  exact upper_bend (outer_axes (axes x c)) (safe x c) close

theorem unique_double (a : Table) (i : ℕ) : num a 0 i = 2 ↔ i = 575130 := by
  simp only [num,score,Nat.zero_add]
  split_ifs <;> simp_all

end

/-- Compute the observed scalars just once per annual state. The cache
has the same values even at arguments outside the stored interval. -/
def sumOn (r : ℕ → Reading) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumOn r k i + score (k+i) (r i) (r (i+1))

theorem sum_eq (a : Table) (k m : ℕ) :
    sumOn (fun i ↦ observation (a i)) k m = counted a k m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumOn,ih,counted]; rfl

def cached (t : Table) (k m s : ℕ) : Bool :=
  let a := (Shared.grid (m+1) 13 t).read
  let r := (Shared.store (m+1) (fun i ↦ observation (a i))).read
  every (fun i ↦ clock (a i) (k+i)) (m+1) &&
  every (fun i ↦ decide (Allowed (r i) (r (i+1)) (score (k+i) (r i) (r (i+1))))) m &&
  decide (0 < m ∧ sumOn r k m = s)

theorem cached_correct (check : cached a k m s = true) : Verified a k m s := by
  apply correct
  simp only [cached,Shared.grid_eq,Shared.table_eq,sum_eq] at check
  exact check

end SS9L.Census
end
