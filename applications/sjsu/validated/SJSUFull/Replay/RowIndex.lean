/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Iterations
public import SJSUFull.Replay.Sound

/-! Reconstruction of all 800 summary checks from the step indices. -/

public section
namespace SJSUReplay.Method
open PlanarSummary

theorem limits_length (rev : Bool) : (limits rev).length = 400 := by
  cases rev <;> decide +kernel

theorem head_budget (r : Row) (rs : List Row) {i : Nat} (hi : i < 10000) :
    budget (r::rs).toArray i = r := by
  simp [budget,show i/10000 = 0 by omega]

theorem tail_budget (r : Row) (rs : List Row) (i : Nat) :
    budget (r::rs).toArray (10000+i) = budget rs.toArray i := by
  simp [budget,show (10000+i)/10000 = i/10000+1 by omega]

theorem recover {a : Series} {k : Nat} {rs : List Row}
    (len : k+10000*rs.length = 4000000)
    (h : ∀ i, i < 10000*rs.length → accept (budget rs.toArray i)
      (a.node (k+i)) (a.jet (k+i)) (a.node (k+i+1)) = true) :
    blocks a k rs = true := by
  induction rs generalizing k with
  | nil =>
    rw [blocks,decide_eq_true_eq]
    simpa using len
  | cons r rs ih =>
    rw [blocks,Bool.and_eq_true,List.all_eq_true]
    rw [List.length_cons] at len h
    constructor
    · intro i hi
      have hlt := List.mem_range.mp hi
      have e := h i (by omega)
      rwa [head_budget _ _ hlt] at e
    apply ih (by omega)
    intro i hi
    have e := h (10000+i) (by omega)
    rwa [tail_budget,← Nat.add_assoc] at e

variable {α : Type} {m : Method α} {x y : α} {n : Nat} {rev : Bool}

theorem Prefix.at_step (h : m.Prefix rev n x) (i : Nat) (hi : i < n) :
    accept (budget (limits rev).toArray i) ((m.series x).node i) ((m.series x).jet i)
      ((m.series x).node (i+1)) = true := by
  have hh := h.steps i hi
  rw [Nat.zero_add] at hh
  exact hh

theorem Prefix.verify (h : m.Prefix rev 4000000 x) :
    SJSUReplay.verify (m.series x) (limits rev) (summary rev) (initial rev) = true := by
  rw [SJSUReplay.verify,Bool.and_eq_true]
  refine ⟨h.first,recover ?_ ?_⟩
  · rw [limits_length]
  intro i hi
  rw [limits_length] at hi
  rw [Nat.zero_add]
  exact h.at_step i hi

theorem prefixes (hp : m.Prefix false 4000000 x) (hn : m.Prefix true 4000000 y) :
    SJSUPacked.FullTest := by
  apply sound (a := m.series x) (b := m.series y)
  rw [passes,Bool.and_eq_true]
  exact ⟨hp.verify,hn.verify⟩

end SJSUReplay.Method
