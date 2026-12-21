/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Blocks
public import SJSUFull.Fast.Result
public import SJSUFull.Flex.Mixed

/-!
A block of the moving-frame proof can be supplied either as a checked
chain of explicit polynomials or as a successful run of any generator.
The start and the prescribed final vertex are fixed. The internally
computed endpoint need only meet the original displacement test.
-/

public section
noncomputable section
namespace SJSUReplace
open SJSUReplay SJSUWords

@[expose] def beginAt (rev : Bool) (k : Nat) (u : Vertex) :=
  if 10000*k = 0 then starts u (initial rev) (summary rev) else vertex u

@[expose] def endAt (rev : Bool) (k : Nat) (w v : Vertex) :=
  settle (rowAt rev (10000*k+9999)) w v

/-- Only u and v are common to adjacent blocks. The last inside vertex w
can differ from v, with all discrepancies charged by the restart proof. -/
structure Block (rev : Bool) (k : Nat) (u v : Vertex) : Prop where
  first : beginAt rev k u = true
  steps : ∃ w, Span (rowAt rev (10000*k)) 10000 u w ∧ endAt rev k w v = true

variable {α : Type} {m : Method α} {x y : α}
variable {rev : Bool} {k : Nat} {u v w : Vertex}

theorem sameRow (rev : Bool) (k i : Nat) (hi : i < 10000) :
    rowAt rev (10000*k+i) = rowAt rev (10000*k) := by
  unfold rowAt budget
  rw [show (10000*k+i)/10000 = (10000*k)/10000 by omega]

theorem fromRun (h : m.block rev k x y = true) :
    Block rev k (m.view x) (m.view y) := by
  obtain ⟨parts,last⟩ := Method.checkpoint_tests h
  refine ⟨?_,(m.series x).node 10000,?_,last⟩
  · rw [Method.block, Method.part, Bool.and_eq_true] at h
    exact h.1
  refine ⟨m.series x,rfl,rfl,?_⟩
  intro i hi
  rw [← sameRow rev k i hi]
  exact parts i hi

theorem fromChain (a : beginAt rev k u = true)
    (steps : Chain test (rowAt rev (10000*k)) 10000 u w)
    (b : endAt rev k w v = true) : Block rev k u v :=
  ⟨a,w,steps.span Input.read SJSUWords.accept_eq,b⟩

theorem fromFast (a : beginAt rev k u = true)
    (steps : Chain SJSUFast.check (rowAt rev (10000*k)) 10000 u w)
    (b : endAt rev k w v = true) : Block rev k u v :=
  fromChain a (SJSUFast.path steps) b

end SJSUReplace
end
