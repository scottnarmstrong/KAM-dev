/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Columns.Tests
public import SJSUFull.Columns.Proposals

/-!
Run the specialized acceptance test on every interval. Only the choice
of proposed coefficients can change which blocks pass.
-/

public section
namespace SJSUColumns
open SJSUReplay SJSUTaylor

@[expose] def scan (r : Array PlanarSummary.Row) (done : Tick → Bool) :
    Nat → Nat → Tick → Vertex → Bool
  | 0, _, x, _ => done x
  | n+1, i, x, u =>
    let (d,y) := SJSUColumns.next x
    let v := observe y
    SJSUColumns.accept (budget r i) u d v && scan r done n (i+1) y v

theorem scan_eq (r : Array PlanarSummary.Row) (done : Tick → Bool)
    (n i : Nat) (x : Tick) (u : Vertex) :
    scan r done n i x u = method.scan r done n i x u := by
  induction n generalizing i x u with
  | zero => rfl
  | succ n ih =>
    rw [scan,Method.scan]
    dsimp only [method]
    rw [equal,ih]
    rfl

@[expose] def part (rev : Bool) (k n : Nat) (x : Tick) (done : Tick → Bool) :=
  let u := observe x
  let ok := if k = 0 then starts u (initial rev) (summary rev) else vertex u
  ok && scan (limits rev).toArray done n k x u

theorem part_eq (rev : Bool) (k n : Nat) (x : Tick) (done : Tick → Bool) :
    part rev k n x done = method.part rev k n x done := by
  simp only [part,Method.part,scan_eq]
  rfl

@[expose, noinline] def checkBlock (rev : Bool) (k : Nat) (f : Nat → Tick) :=
  let r := budget (limits rev).toArray (10000*k+9999)
  part rev (10000*k) 10000 (f k) (fun t => settle r (observe t) (observe (f (k+1))))

theorem block_eq (rev : Bool) (k : Nat) (f : Nat → Tick) :
    checkBlock rev k f = method.block rev k (f k) (f (k+1)) := by
  unfold checkBlock Method.block
  rw [part_eq]
  rfl

end SJSUColumns
