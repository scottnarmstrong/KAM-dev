/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Tests
public import SJSUFull.Replay.Generator

/-!
Only the endpoints and the length of a checked chain occur in the
public statement for a group of steps. Internal records stay local.
-/

public section
namespace SJSUWords
open SJSUReplay PlanarSummary

abbrev Test (α : Type) := Row → Vertex → α → Vertex → Bool

inductive Chain {α : Type} (f : Test α) (r : Row) : Nat → Vertex → Vertex → Prop where
  | one {u v : Vertex} (d : α) (h : f r u d v = true) : Chain f r 1 u v
  | append {u v w : Vertex} {m n : Nat}
      (h : Chain f r m u v) (g : Chain f r n v w) : Chain f r (m+n) u w

@[expose] def headRow (rev : Bool) : Row :=
  (limits rev).headD ⟨0,0,0,0,0,PlanarSummary.empty.obs⟩

@[expose] def Begins (rev : Bool) (x : Vertex) :=
  starts x (initial rev) (summary rev) = true

@[expose] def Path {α : Type} (f : Test α) (rev : Bool) (n : Nat) :=
  ∃ x y, Begins rev x ∧ Chain f (headRow rev) n x y

end SJSUWords
