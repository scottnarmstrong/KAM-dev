/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Vertex
public import SJSUFull.Ten.Interval
public import SJSUFull.Ten.Proposal

/-!
One block advances 10,000 quarter years. Both a rejected candidate and
the reason for trying it are irrelevant to the proof. Only an accepted
polynomial can contribute a step. Each block checks the endpoint supplied
by the next one.
-/

public section
namespace SJSUReplay.Ten
open SJSUTaylor

@[expose, noinline] def attempt (s : Tick) (u : Vertex) (retry : Bool) : Option (Tick × Vertex) :=
  let (d,y) := trial s retry
  let v := observe y
  if vertex v && interval d u v then some (y,v) else none

@[expose] def advanceOne (s : Tick) (u : Vertex) : Option (Tick × Vertex) :=
  match attempt s u false with
  | none => attempt s u true
  | some a => some a

@[expose] def follow (t : Vertex) : Nat → Tick → Vertex → Bool
  | 0, _, u => nearby u t
  | n+1, s, u =>
    match advanceOne s u with
    | none => false
    | some (y,v) => follow t n y v

@[expose] def block (rev : Bool) (k : Nat) (s t : Tick) :=
  let u := observe s
  let v := observe t
  vertex u && vertex v && (decide (k ≠ 0) || origin rev u) && follow v 10000 s u

@[expose] def passes (rev : Bool) (x : Nat → Tick) (n : Nat) :=
  (List.range n).all fun k => block rev k (x k) (x (k+1))

@[expose] def test (x y : Nat → Tick) (n : Nat) :=
  decide (0 < n ∧ n ≤ 4000) && passes false x n && passes true y n

end SJSUReplay.Ten
