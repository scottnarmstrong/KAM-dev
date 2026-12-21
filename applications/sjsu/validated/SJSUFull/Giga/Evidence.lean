/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Giga.Cover
public import SJSUFull.Replay.Read

/-!
Select a single sequence of polynomials from the successful comparisons.
Each time index occurs once. The endpoint charge is only permitted when
the index advances to a multiple of 10,000.
-/
public section
namespace SJSUReplay.Giga

structure Ready (plan : Plan) (a : Series) (rev : Bool) (n : Nat) : Prop where
  start : (a.node 0).z = SJSUReplay.initial rev
  good : ∀ i, i ≤ n → vertex plan (a.node i) = true
  path : ∀ i, i < n → ∃ w, interval (a.jet i) (a.node i) w = true ∧
    (w = a.node (i+1) ∨ ((i+1)%10000 = 0 ∧ nearby w (a.node (i+1)) = true))

variable {plan : Plan} {rev : Bool} {x : Nat → SJSUTaylor.Tick} {n : Nat}

theorem of_blocks (hn : 0 < n)
    (h : ∀ k, k < n → block plan rev k (x k) (x (k+1)) = true) :
    ∃ a : Series, Ready plan a rev (10000*n) := by
  obtain ⟨v,h0,_,passed⟩ := combined hn h
  have hs : (v 0).z = SJSUReplay.initial rev := by
    rw [h0]
    funext j
    exact of_decide_eq_true (all12_true (initial (h 0 hn)) j)
  have hg (i : Nat) (hi : i ≤ 10000*n) : vertex plan (v i) = true := by
    cases i with
    | zero => exact (passed 0 (Nat.zero_le _) (by omega)).left
    | succ i => exact (passed i (Nat.zero_le _) hi).right
  have step (i : Nat) : ∃ d, i < 10000*n → ∃ w, interval d (v i) w = true ∧
      (w = v (i+1) ∨ ((i+1)%10000 = 0 ∧ nearby w (v (i+1)) = true)) := by
    by_cases hi : i < 10000*n
    · obtain ⟨d,hd⟩ := (passed i (Nat.zero_le _) hi).localTest
      exact ⟨d,fun _ => hd⟩
    obtain ⟨d,_⟩ := (passed 0 (Nat.zero_le _) (by omega)).localTest
    exact ⟨d,fun hl => (hi hl).elim⟩
  let d := fun i => (step i).choose
  exact ⟨⟨v,d⟩,hs,hg,fun i hi => (step i).choose_spec hi⟩

end SJSUReplay.Giga
