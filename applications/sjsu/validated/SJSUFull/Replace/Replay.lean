/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replace.Block

/-!
Expose the checked data as a rule by indexing the sequence of internal
vertices. Only the prescribed endpoints are shared with adjacent blocks.
-/

public section
noncomputable section
namespace SJSUReplace
open SJSUReplay SJSUWords

abbrev Cursor := Nat × Vertex

@[expose] def record (a : Series) : Method Cursor where
  view x := x.2
  propose x := (a.jet x.1,x.1+1,a.node (x.1+1))

theorem scan (a : Series) (rev : Bool) (k : Nat) (done : Vertex → Bool)
    (steps : ∀ i, i < 10000 → accept (rowAt rev (10000*k)) (a.node i)
      (a.jet i) (a.node (i+1)) = true)
    (n i : Nat) (len : i+n = 10000) :
    (record a).scan (limits rev).toArray (fun x => done x.2) n (10000*k+i)
      (i,a.node i) (a.node i) = done (a.node 10000) := by
  induction n generalizing i with
  | zero =>
    rw [Method.scan]
    exact congrArg (fun j => done (a.node j)) len
  | succ n ih =>
    rw [Method.scan]
    change (accept (rowAt rev (10000*k+i)) (a.node i) (a.jet i) (a.node (i+1)) &&
      (record a).scan (limits rev).toArray (fun x => done x.2) n (10000*k+i+1)
      (i+1,a.node (i+1)) (a.node (i+1))) = _
    have hi : i < 10000 := by omega
    rw [sameRow rev k i hi,steps i hi,Bool.true_and,Nat.add_assoc,ih (i+1) (by omega)]

variable {rev : Bool} {k : Nat} {u v : Vertex}

theorem Block.run (h : Block rev k u v) :
    ∃ a : Series, (record a).block rev k (0,u) (0,v) = true := by
  obtain ⟨first,w,⟨a,left,right,steps⟩,last⟩ := h
  subst u w
  refine ⟨a,?_⟩
  let done := fun t => endAt rev k t v
  have hh := scan a rev k done steps 10000 0 rfl
  change (beginAt rev k (a.node 0) &&
    (record a).scan (limits rev).toArray (fun x => done x.2) 10000 (10000*k)
      (0,a.node 0) (a.node 0)) = true
  rw [Bool.and_eq_true]
  exact ⟨first,hh.trans last⟩

end SJSUReplace
end
