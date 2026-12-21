/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Direct
public import SJSUFull.Giga.Evidence
public import SJSUFull.Ten.Evidence

/-! Obtain one consistent sequence of vertices and polynomials. -/

public section
namespace SJSUFeed
open SJSUReplay SJSUTaylor

structure Rules.Supplied (r : Rules) (a : Series) (rev : Bool) (n : Nat) : Prop where
  start : (a.node 0).z = SJSUReplay.initial rev
  good : ∀ i, i ≤ n → r.vertex (a.node i) = true
  path : ∀ i, i < n → ∃ w, r.interval (a.jet i) (a.node i) w = true ∧
    (w = a.node (i+1) ∨ ((i+1)%10000 = 0 ∧ r.nearby w (a.node (i+1)) = true))

variable {r : Rules} {s t : Tick} {rev : Bool} {n : Nat}

theorem supplied (h : r.Segment rev 0 n s t) : ∃ a : Series, r.Supplied a rev n := by
  obtain ⟨hn,v,h0,_,passed⟩ := h.tests
  have hs : (v 0).z = SJSUReplay.initial rev := by
    rw [h0]
    funext j
    exact of_decide_eq_true (all12_true (h.origin rfl) j)
  have hg (i : Nat) (hi : i ≤ n) : r.vertex (v i) = true := by
    cases i with
    | zero => exact (passed 0 (Nat.zero_le _) hn).left
    | succ i => exact (passed i (Nat.zero_le _) hi).right
  have step (i : Nat) : ∃ d, i < n → ∃ w, r.interval d (v i) w = true ∧
      (w = v (i+1) ∨ ((i+1)%10000 = 0 ∧ r.nearby w (v (i+1)) = true)) := by
    by_cases hi : i < n
    · obtain ⟨d,hd⟩ := (passed i (Nat.zero_le _) hi).localTest
      exact ⟨d,fun _ => hd⟩
    obtain ⟨d,_⟩ := (passed 0 (Nat.zero_le _) hn).localTest
    exact ⟨d,fun hl => (hi hl).elim⟩
  let d := fun i => (step i).choose
  exact ⟨⟨v,d⟩,hs,hg,fun i hi => (step i).choose_spec hi⟩

theorem tenReady (h : ten.Segment rev 0 n s t) : ∃ a : Series, Ten.Ready a rev n := by
  obtain ⟨a,b,c,d⟩ := supplied h
  exact ⟨a,b,c,d⟩

theorem longReady {p : Giga.Plan} (h : (long p).Segment rev 0 n s t) :
    ∃ a : Series, Giga.Ready p a rev n := by
  obtain ⟨a,b,c,d⟩ := supplied h
  exact ⟨a,b,c,d⟩

end SJSUFeed
