/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replace.Range

/-!
Insert a checked first block, keeping the remaining vertices and all
subsequent proofs. This also covers a change in the initial representation.
-/

public section
noncomputable section
namespace SJSUReplace
open SJSUReplay SJSUWords

variable {rev : Bool} {u w : Vertex} {x : Nat → Vertex} {n : Nat}

theorem headBlock {v : Vertex} (a : Begins rev u)
    (steps : Chain SJSUFast.check (headRow rev) 10000 u w)
    (b : endAt rev 0 w v = true) : Block rev 0 u v := by
  refine fromFast (k := 0) (rev := rev) (u := u) a ?_ b
  rw [rowAt,first_row rev (by decide : 10000*0 < 10000)]
  exact steps

@[expose] def prepend (u : Vertex) (x : Nat → Vertex) : Nat → Vertex
  | 0 => u
  | k+1 => x (k+1)

theorem prepend_range (a : Block rev 0 u (x 1)) (h : Range rev x 1 n) :
    Range rev (prepend u x) 0 n := by
  have ha : Range rev (prepend u x) 0 (0+1) := single a
  refine ha.append (h.change ?_)
  intro t ht _
  cases t with
  | zero => omega
  | succ _ => rfl

@[expose] def firstTwo (u v : Vertex) (x : Nat → Vertex) : Nat → Vertex
  | 0 => u
  | 1 => v
  | k+2 => x (k+2)

theorem prepend_pair {v : Vertex} {y : Nat → Vertex} (a : Block rev 0 u v)
    (b : Block rev 1 v (y 2)) (h : Range rev y 2 n) :
    Range rev (firstTwo u v y) 0 n := by
  have ha : Range rev (firstTwo u v y) 0 (0+1) := single a
  have hb : Range rev (firstTwo u v y) 1 (1+1) := single b
  refine (ha.append hb).append (h.change ?_)
  intro t ht _
  obtain ⟨k,rfl⟩ : ∃ k, t = k+2 := ⟨t-2, by omega⟩
  rfl

end SJSUReplace
end
