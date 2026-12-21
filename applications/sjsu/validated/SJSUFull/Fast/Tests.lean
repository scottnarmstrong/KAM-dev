/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Rows

/-!
Numerical tests for a quarter year. These definitions are independent of
the proofs of their correctness, so checking individual steps requires
only the arithmetic part of the application.
-/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix SJSUWords

@[expose] def slopeNumerator (w n : Nat) (p : Int) : Int :=
  let b : Int := radix w
  let m := 4*b-1
  (((p*4^n+b) / m + b) % m) - b

@[expose] def speedEnd (w n : Nat) (p z : Int) :=
  decide (((slopeNumerator w n p - z*4^(n-1)).natAbs : Int) ≤ 2*4^(n-1))

@[expose] def ends (w b n : Nat) (p : SJSUWords.Table) (u v : Point) :=
  all3 fun i => all2 fun a =>
    let x := p i a
    let y := value w b n x
    (lead w b n x == u (0,i,a)) && (SJSUWords.next w b n x == u (1,i,a)) &&
      endpoint w n y (v (0,i,a)) && speedEnd w n y (v (1,i,a))

@[expose] def join (d : Input) (u v : Vertex) :=
  ends 543 165 75 d.x u.z v.z &&
    all12 fun j => ends 383 99 45 (d.y j) (fun i => u.f i j) (fun i => v.f i j)

@[expose] def tally (w n : Nat) (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tally w n f x k + ((x &&& selector w f k n 0) <<< k)

@[expose] def accel (w b n depth x : Nat) : Int :=
  let v := tally w n falling (clip w b n x) depth
  let z := tally w n falling (SJSUWords.offset w b n) depth
  ((v:Int)-(z:Int)) / (radix w:Int)^2

@[expose] def rebase (w z : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % radix w + (rebase w z n (x >>> (w+1)) <<< (z+1))

@[expose] def atBase (w z b n x : Nat) : Int :=
  (rebase w z n (clip w b n x):Int) - (SJSUWords.offset z b n:Int)

@[expose] def wider (w z b n k x : Nat) : Int :=
  (widen (w+1) (z+1) k (clip w b n x):Int) - (SJSUWords.offset z b n:Int)

@[expose] def usingWord (d : Pair) (r : Interaction) (star : Bool) (x : Int) :=
  let s := value 543 330 149 r.s
  let w := value 543 162 73 r.w
  let a := lead 543 330 149 r.s
  let b := lead 543 162 73 r.w
  let cap := if star then a.toNat/4 else (3*a.toNat)/2
  decide ((if star then 22 else 10 : Int)*2^320 < a) &&
  decide (a ≤ 1024*2^320) && SJSUPacked.lanes (x-a) 148 cap 1 &&
  weighted 543 (s-square d) 148 320 15 (10^38) &&
  decide ((a^3*b^2-solar^2*2^960).natAbs ≤ 2^(1280-126)) && decide (0 < b) &&
  weighted 543 (2*s*forceSlope r.w+3*distanceSlope r.s*w) 219 480 2 (10^34)

@[expose] def radial (d : Pair) (r : Interaction) (star : Bool) :=
  usingWord d r star (wider 543 895 330 149 8 r.s)

@[expose] def localTest (d : Pair) (r : Interaction) (star : Bool) : Bool :=
  let s := square d
  let w := value 543 162 73 r.w
  radial d r star &&
    all2 fun i => all2 fun k =>
      decide (k < i) || jacobianCost (s*wider 383 543 99 43 6 (r.j i k)*2^64 - w*factor d i k)

@[expose] def edges (d : Input) (x : Fields) : Bool :=
  all3 (fun i => localTest (x i) (d.sun i) true) &&
  all3 fun i => all3 fun k => decide (k ≤ i) ||
    localTest (SJSUReplay.offset x i k) (d.pair i k) false

@[expose] def dynamics (d : Input) (x : Fields) : Bool :=
  all2 fun a =>
    let f := tab3 fun i => value 543 162 73 (d.sun i).w * x i a
    let g := pairwise fun i k => value 543 162 73 (d.pair i k).w * (x i a - x k a)
    bindTable g fun l => bindTable f fun h => all3 fun i =>
      weighted 543 (positionAccel (d.x i a)*2^320 + combine i h (l i)) 146 480 5 (10^34)

@[expose] def evolution (d : Input) : Bool :=
  let sun := tab3 fun i => matrix (d.sun i)
  let pair := tab3 fun i => tab3 fun k => matrix (d.pair i k)
  bindTable sun fun s => bindTable pair fun p => all12 fun j =>
    bindTable (column (d.y j)) fun y =>
    all2 fun a =>
      let f := tab3 fun i => act (s i).get a (y i)
      let g := pairwise fun i k => act ((p i).get k).get a (SJSUReplay.offset y i k)
      bindTable g fun l => bindTable f fun h => all3 fun i =>
        transportCost (frameAccel (d.y j i a)*2^256 + combine i h (l i))

@[expose] def check (r : PlanarSummary.Row) (u : Vertex) (d : Input) (v : Vertex) :=
  let x := fields 543 165 75 d.x
  decide (u.b ≤ (r.frame+1)*2^48) && decide (v.p ≤ r.inverse) &&
    nodeTest v && (join d u v && edges d x && dynamics d x && evolution d)

end SJSUFast
