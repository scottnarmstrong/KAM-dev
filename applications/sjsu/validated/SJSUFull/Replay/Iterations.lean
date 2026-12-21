/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Generator

/-!
The streaming program checks every step in the indicated interval. Two
separately computed segments may be joined at a common generator state.
-/

public section
namespace SJSUReplay.Method
variable {α : Type} (m : Method α)

@[expose] def iterate (x : α) : Nat → α
  | 0 => x
  | i+1 => (m.propose (iterate x i)).2

@[expose] def series (x : α) : Series where
  node i := m.view (m.iterate x i)
  jet i := (m.propose (m.iterate x i)).1

theorem iterate_add (x : α) (i j : Nat) :
    m.iterate x (i+j) = m.iterate (m.iterate x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun y => (m.propose y).2) ih

theorem move (x : α) (i : Nat) :
    m.iterate x (i+1) = m.iterate (m.propose x).2 i := by
  rw [Nat.add_comm,iterate_add]
  rfl

@[expose] def one (rev : Bool) (k : Nat) (x : α) :=
  let step := m.propose x
  accept (budget (limits rev).toArray k) (m.view x) step.1 (m.view step.2)

@[expose] def Checked (rev : Bool) (k n : Nat) (x : α) : Prop :=
  ∀ i, i < n → m.one rev (k+i) (m.iterate x i) = true

variable {m} {x y z : α} {k n p : Nat} {rev : Bool} {done : α → Bool}

theorem checked_scan
    (h : m.scan (limits rev).toArray done n k x (m.view x) = true) :
    m.Checked rev k n x ∧ done (m.iterate x n) = true := by
  induction n generalizing k x with
  | zero =>
    rw [scan] at h
    exact ⟨by intro i hi; omega,h⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    obtain ⟨steps,last⟩ := ih h.2
    rw [move]
    refine ⟨?_,last⟩
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [move,show k+(i+1) = k+1+i by omega]
      exact steps i (by omega)

theorem checked_part (h : m.part rev k n x done = true) :
    m.Checked rev k n x ∧ done (m.iterate x n) = true := by
  rw [part,Bool.and_eq_true] at h
  exact checked_scan h.2

structure Prefix (m : Method α) (rev : Bool) (n : Nat) (x : α) : Prop where
  first : starts (m.view x) (initial rev) (summary rev) = true
  steps : m.Checked rev 0 n x

theorem prefix_part (h : m.part rev 0 n x done = true) : m.Prefix rev n x := by
  have hc := (checked_part h).1
  simp only [part,Bool.and_eq_true] at h
  exact ⟨h.1,hc⟩

theorem prefix_run (h : m.run rev n x = true) : m.Prefix rev n x :=
  prefix_part h

theorem Checked.append (h : m.Checked rev k n x)
    (tail : m.Checked rev (k+n) p (m.iterate x n)) : m.Checked rev k (n+p) x := by
  intro i hi
  by_cases hit : i < n
  · exact h i hit
  obtain ⟨j,rfl⟩ : ∃ j, i = n+j := ⟨i-n,by omega⟩
  rw [iterate_add, ← Nat.add_assoc]
  exact tail j (by omega)

structure Segment (m : Method α) (rev : Bool) (k n : Nat) (x y : α) : Prop where
  start : k = 0 → starts (m.view x) (initial rev) (summary rev) = true
  steps : m.Checked rev k n x
  last : m.iterate x n = y

theorem segment [DecidableEq α] (h : m.between rev k n x y = true) :
    m.Segment rev k n x y := by
  have hc := checked_part (done := fun t => decide (t = y)) h
  refine ⟨?_,hc.1,of_decide_eq_true hc.2⟩
  intro hk
  subst k
  exact (prefix_part (done := fun t => decide (t = y)) h).first

theorem Segment.append (h : m.Segment rev k n x y)
    (t : m.Segment rev (k+n) p y z) : m.Segment rev k (n+p) x z := by
  refine ⟨h.start, h.steps.append ?_, ?_⟩
  · rw [h.last]
    exact t.steps
  rw [iterate_add,h.last,t.last]

theorem Segment.prefix (h : m.Segment rev 0 n x y) : m.Prefix rev n x :=
  ⟨h.start rfl,h.steps⟩

end SJSUReplay.Method
