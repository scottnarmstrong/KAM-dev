/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Giga.Plans
public import SJSUFull.Giga.Interval
public import SJSUFull.Ten.Proposal

/-!
One block advances 10,000 quarter years. Both a rejected candidate and
the reason for trying it are irrelevant to the proof. Only an accepted
polynomial can contribute a step. Each block checks the endpoint supplied
by the next one.
-/

public section
namespace SJSUReplay.Giga
open SJSUTaylor

@[expose, noinline] def trial (s : Tick) (retry : Bool) : Jet × Tick :=
  let x := Ten.center (if retry then 1000 else 171) s.z
  let p := x.w.size/6
  let m := min (if retry then 47 else Ten.order x.w 93) p
  let j := SJSUFlex.Adaptive.jac m x
  let (y,nextY) := SJSUColumns.frame m s.f j
  (Ten.toSeries p m x j y,⟨advance x.x 6 (p+1),nextY⟩)

variable (p : Plan)

@[expose, noinline] def attempt (s : Tick) (u : Vertex) (retry : Bool) : Option (Tick × Vertex) :=
  let (d,y) := trial s retry
  let v := observe y
  if vertex p v && interval d u v then some (y,v) else none

@[expose] def advanceOne (s : Tick) (u : Vertex) : Option (Tick × Vertex) :=
  match attempt p s u false with
  | none => attempt p s u true
  | some a => some a

@[expose] def follow (t : Vertex) : Nat → Tick → Vertex → Bool
  | 0, _, u => nearby u t
  | n+1, s, u =>
    match advanceOne p s u with
    | none => false
    | some (y,v) => follow t n y v

@[expose] def block (rev : Bool) (k : Nat) (s t : Tick) :=
  let u := observe s
  let v := observe t
  vertex p u && vertex p v && (decide (k ≠ 0) || Ten.origin rev u) && follow p v 10000 s u

@[expose] def passes (rev : Bool) (x : Nat → Tick) (n : Nat) :=
  (List.range n).all fun k => block p rev k (x k) (x (k+1))

@[expose] def test (x y : Nat → Tick) (n : Nat) :=
  decide (0 < n ∧ n ≤ p.blocks) && passes p false x n && passes p true y n

end SJSUReplay.Giga
