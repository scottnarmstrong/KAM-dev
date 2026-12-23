/-
Copyright (c) 2026. All rights reserved.
-/
module
public import YearResult
import Mathlib.Tactic.NormNum

/-!
# Attaching an existing annual proof to a common table

Indices are absolute and the two subpaths share one row. The
middle of a long path can be cut at an arbitrary integer year.
-/
@[expose] public section
noncomputable section
namespace SS9L.Census
open SS9
open SS9.Wide (Node)
open Recorded (Table stack)

def tail (r : Table) (k : ℕ) : Table := fun i ↦ r (k+i)

variable {r : Table} {k m n : ℕ} {a b d : Node}

theorem put_back (r : Table) (k : ℕ) : stack r (tail r k) k = r := by
  funext i
  by_cases h : i < k
  · exact ite_eq_left h
  · simp only [stack,ite_eq_right h,tail,Nat.add_sub_of_le (le_of_not_gt h)]

abbrev Interval (r : Table) (k m : ℕ) (a b : Node) := History (tail r k) k m a b

theorem single (h : Size.Part (128*k) (128*(k+1)) n a b)
    (l : fits (r k) a = true) (u : fits (r (k+1)) b = true) :
    Interval r k 1 a b :=
  History.one h l u

theorem combine (l : Interval r k m a b) (u : Interval r (k+m) n b d) :
    Interval r k (m+n) a d := by
  have H := History.join l u rfl
  have p : tail r (k+m) = tail (tail r k) m := by
    funext j
    simp only [tail,Nat.add_assoc]
  rw [p,put_back] at H
  exact H

theorem initial_history (h : Interval r 0 m a b) : History r 0 m a b := by
  have e : tail r 0 = r := by funext i; simp only [tail,Nat.zero_add]
  rw [← e]
  exact h

theorem actual (h : Verified r 0 1000000 4212)
    (l : Interval r 0 150000 a b) {e : Node}
    (p : Interval r 150000 850000 d e) (j : Interface a b d)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Outcome x₀ 1000000 4212 := by
  have v : Verified (stack r (tail r 150000) 150000) 0 1000000 4212 := by
    rw [put_back]
    exact h
  exact million (initial_history l) p j rfl v x₀ box

end SS9L.Census
end
end
