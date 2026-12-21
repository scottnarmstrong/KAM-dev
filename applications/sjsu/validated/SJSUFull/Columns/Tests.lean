/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Series

/-!
Specialize the test for the 149 squared-distance coefficients to keep
its fixed masks out of the inner loop. Compute each coefficient bound once.
The resulting test is definitionally equal to the original one.
-/

public section
namespace SJSUColumns
open SJSUReplay SJSUPacked

@[expose, noinline] def boundedCoefficients (c : List Int) (n bits : Nat) : Bool :=
  let v := 2^bits
  c.length == n+1 && c.all (fun a => decide (a.natAbs ≤ v))

@[expose, noinline] def shortLanes (p : Int) (cap : Nat) : Bool :=
  let bias := (cap * ones (base*1) 148 : Nat)
  let mask := (base/2) * ones base 148
  let left := (bias : Int) + p
  let right := (bias : Int) - p
  decide (0 ≤ left) && decide (0 ≤ right) &&
    (left.toNat &&& mask == 0) && (right.toNat &&& mask == 0)
@[expose] def close (c : List Int) (z : Int) :=
  let p := 4*c.foldl (fun p a => 4*p+a) 0
  decide (((p-z*4^c.length).natAbs : Int) ≤ 2*4^c.length)

@[expose] def meeting (x : Track) (n b : Nat) (u v : Point) :=
  all3 fun i => all2 fun a =>
    let c := x i a
    boundedCoefficients c n b && (c[0]? == some (u (0,i,a))) && (c[1]? == some (u (1,i,a))) &&
      close c (v (0,i,a)) && close (derivative c) (v (1,i,a))

@[expose] def meet (d : Jet) (u v : Vertex) :=
  meeting d.x 74 165 u.z v.z &&
    all12 fun j => meeting (d.y j) 44 99 (fun i => u.f i j) (fun i => v.f i j)

@[expose, inline] def square (d : Pair) := d 0 * d 0 + d 1 * d 1

@[expose, inline] def rad (d : Pair) (r : Edge) (star : Bool) :=
  let s := encode 543 r.s
  let w := encode 543 r.w
  let a := r.s[0]?.getD 0
  let b := r.w[0]?.getD 0
  let cap := if star then a.toNat/4 else (3*a.toNat)/2
  boundedCoefficients r.s 148 330 && boundedCoefficients r.w 72 162 &&
  decide ((if star then 22 else 10 : Int)*2^320 < a) &&
  decide (a ≤ 1024*2^320) && shortLanes (encode 895 r.s-a) cap &&
  weighted 543 (s-square d) 148 320 15 (10^38) &&
  decide ((a^3*b^2-solar^2*2^960).natAbs ≤ 2^(1280-126)) && decide (0 < b) &&
  weighted 543 (2*s*encode 543 (derivative r.w)+3*encode 543 (derivative r.s)*w) 219 480 2 (10^34)

@[expose, inline] def factor (d : Pair) (i k : Axis) :=
  if i = k then square d - 3*d i*d k else -3*d i*d k

@[expose] def edge (d : Pair) (r : Edge) (star : Bool) : Bool :=
  let s := square d
  let w := encode 543 r.w
  rad d r star &&
    all2 fun i => all2 fun k =>
      decide (k < i) || boundedCoefficients (r.j i k) 42 99 &&
      jacobianCost (s*encode 543 (r.j i k)*2^64 - w*factor d i k)

@[expose] def edges (d : Jet) (x : Fields) :=
  all3 (fun i => edge (x i) (d.sun i) true) &&
  all3 fun i => all3 fun k => decide (k ≤ i) || edge (offset x i k) (d.pair i k) false

@[expose] def interval (d : Jet) (u v : Vertex) :=
  let x := coded 543 d.x
  meet d u v && edges d x.get && state d x.get && transport d

@[expose] def accept (r : PlanarSummary.Row) (u : Vertex) (d : Jet) (v : Vertex) : Bool :=
  decide (u.b ≤ (r.frame+1)*2^48) && decide (v.p ≤ r.inverse) &&
  vertex v && interval d u v

theorem equal (r : PlanarSummary.Row) (u : Vertex) (d : Jet) (v : Vertex) :
    accept r u d v = SJSUReplay.accept r u d v := by
  rfl

end SJSUColumns
