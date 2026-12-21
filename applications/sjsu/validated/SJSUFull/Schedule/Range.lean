/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Schedule.Run

/-!
For a fixed direction and table of starts, arbitrary adjacent groups of
successful Boolean checks can be joined without recomputing a block.
-/

public section
namespace SJSUSchedule

@[expose] def Range (p : Plan) (rev : Bool) (x : String) (i j : Nat) :=
  ∀ k, i ≤ k → k < j → single p rev k x = true

variable {p : Plan} {rev : Bool} {x y : String} {i j k n : Nat}

theorem isolated (h : single p rev k x = true) : Range p rev x k (k+1) := by
  intro l hl hk
  rwa [show l = k by omega]

theorem Range.append (a : Range p rev x i j) (b : Range p rev x j k) : Range p rev x i k := by
  intro l hl hk
  by_cases q : l < j
  · exact a l hl q
  exact b l (by omega) hk

theorem range_iff : Range p rev x 0 n ↔ part p rev n x = true := by
  simp only [Range,Nat.zero_le,true_implies,part,List.all_eq_true,List.mem_range]

theorem assemble (hp : 0 < n) (hn : n ≤ 400)
    (a : Range p false x 0 n) (b : Range p true y 0 n) :
    passes p n x y = true := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨hp,hn⟩,range_iff.mp a⟩,range_iff.mp b⟩

end SJSUSchedule
