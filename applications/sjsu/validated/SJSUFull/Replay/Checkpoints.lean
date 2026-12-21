/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Generator

/-!
Parallel evaluation from checkpoints. The last generated state of a block
may differ from the prescribed start of the next. The extra error is tested
in every coordinate and every frame entry, and paid only at such boundaries.
-/

public section
namespace SJSUReplay
open PlanarSummary

@[expose] def nearby (a b : Vertex) : Bool :=
  all12 fun i => decide ((a.z i-b.z i).natAbs ≤ 2^56) &&
    all12 fun j => decide ((a.f i j-b.f i j).natAbs ≤ 2^56)

@[expose] def settle (r : Row) (a b : Vertex) :=
  vertex b && decide (b.p ≤ r.inverse) && nearby a b

namespace Method
variable {α : Type} (m : Method α)

/-- Block number k, evaluated from its own checkpoint. -/
@[expose] def block (rev : Bool) (k : Nat) (x y : α) : Bool :=
  let r := budget (limits rev).toArray (10000*k+9999)
  m.part rev (10000*k) 10000 x (fun t => settle r (m.view t) (m.view y))

@[expose] def blocksPass (rev : Bool) (f : Nat → α) (count : Nat) :=
  (List.range count).all fun k => m.block rev k (f k) (f (k+1))

end Method
end SJSUReplay
