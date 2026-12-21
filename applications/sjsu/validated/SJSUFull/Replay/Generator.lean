/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Series

/-!
A proposer may be any pair of total functions. It need not implement a
particular differential equation. The checks use just its output. Retaining
only the current state and the next step makes sequential evaluation possible.
-/

public section
namespace SJSUReplay
open PlanarSummary

structure Method (α : Type) where
  view : α → Vertex
  propose : α → Jet × α

@[expose] def limits (rev : Bool) : List Row :=
  if rev then backwardRows else forwardRows

@[expose] def summary (rev : Bool) : Summary :=
  if rev then backwardSummary else forwardSummary

@[expose] def budget (r : Array Row) (i : Nat) : Row :=
  r[i/10000]?.getD ⟨0,0,0,0,0,PlanarSummary.empty.obs⟩

namespace Method
variable {α : Type} (m : Method α)

@[expose] def scan (r : Array Row) (done : α → Bool) : Nat → Nat → α → Vertex → Bool
  | 0, _, x, _ => done x
  | n+1, i, x, u =>
    let (d,y) := m.propose x
    let v := m.view y
    accept (budget r i) u d v && scan r done n (i+1) y v

/-- Check the indicated segment, with an additional condition at its end. -/
@[expose] def part (rev : Bool) (k n : Nat) (x : α) (done : α → Bool) :=
  let u := m.view x
  let ok := if k = 0 then starts u (initial rev) (summary rev) else vertex u
  ok && m.scan (limits rev).toArray done n k x u

/-- A prefix, starting at the epoch, without an extra terminal condition. -/
@[expose] def run (rev : Bool) (n : Nat) (x : α) :=
  m.part rev 0 n x (fun _ => true)

/-- A segment between prescribed states, for independent checking. -/
@[expose] def between [DecidableEq α] (rev : Bool) (k n : Nat) (x y : α) :=
  m.part rev k n x (fun t => decide (t = y))

end Method
end SJSUReplay
