/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Columns.Tests

/-!
Ten million years. The position and frame polynomials may have degrees
80 and 48 respectively. The tests include every coefficient in the
residuals. Both the original inputs and the arithmetic are integer valued.
-/

public section
namespace SJSUReplay.Ten
open SJSUPacked (derivative base ones)

@[expose, noinline] def jacobianCost (p : Int) := weighted 543 p 238 480 7 (10^22)
@[expose, noinline] def transportCost (p : Int) := weighted 383 p 94 352 49 (10^21)

@[expose, noinline] def shortLanes (p : Int) (cap : Nat) : Bool :=
  let bias := (cap * ones (base*1) 160 : Nat)
  let mask := (base/2) * ones base 160
  let left := (bias : Int) + p
  let right := (bias : Int) - p
  decide (0 ≤ left) && decide (0 ≤ right) &&
    (left.toNat &&& mask == 0) && (right.toNat &&& mask == 0)

@[expose] def meet (d : Jet) (u v : Vertex) :=
  meeting d.x 80 165 u.z v.z &&
    all12 fun j => meeting (d.y j) 48 99 (fun i => u.f i j) (fun i => v.f i j)

@[expose, inline] def rad (d : Pair) (r : Edge) (star : Bool) :=
  let s := encode 543 r.s
  let w := encode 543 r.w
  let a := r.s[0]?.getD 0
  let b := r.w[0]?.getD 0
  let cap := if star then a.toNat/4 else (3*a.toNat)/2
  SJSUColumns.boundedCoefficients r.s 160 330 && SJSUColumns.boundedCoefficients r.w 78 162 &&
  decide ((if star then 22 else 10 : Int)*2^320 < a) &&
  decide (a ≤ 1024*2^320) && shortLanes (encode 895 r.s-a) cap &&
  weighted 543 (s-square d) 160 320 6 (10^42) &&
  decide ((a^3*b^2-solar^2*2^960).natAbs ≤ 2^(1280-128)) && decide (0 < b) &&
  weighted 543 (2*s*encode 543 (derivative r.w)+3*encode 543 (derivative r.s)*w) 237 480 9 (10^39)

@[expose] def edge (d : Pair) (r : Edge) (star : Bool) : Bool :=
  let s := square d
  let w := encode 543 r.w
  rad d r star &&
    all2 fun i => all2 fun k =>
      decide (k < i) || SJSUColumns.boundedCoefficients (r.j i k) 46 99 &&
      jacobianCost (s*encode 543 (r.j i k)*2^64 - w*factor d i k)

@[expose] def edges (d : Jet) (x : Fields) :=
  all3 (fun i => edge (x i) (d.sun i) true) &&
  all3 fun i => all3 fun k => decide (k ≤ i) || edge (offset x i k) (d.pair i k) false

@[expose] def state (d : Jet) (x : Fields) :=
  all2 fun a =>
    let f := tab3 fun i => encode 543 (d.sun i).w * x i a
    let g := pairwise fun i k => encode 543 (d.pair i k).w * (x i a - x k a)
    bindTable g fun l => bindTable f fun h => all3 fun i =>
      weighted 543 (twice 543 d.x i a*2^320 + combine i h (l i)) 158 480 4 (10^42)

@[expose] def transport (d : Jet) :=
  let sun := tab3 fun i => tensor (d.sun i)
  let pair := tab3 fun i => tab3 fun k => tensor (d.pair i k)
  bindTable sun fun s => bindTable pair fun p => all12 fun j =>
    bindTable (coded 383 (d.y j)) fun y =>
    all2 fun a =>
      let f := tab3 fun i => act (s i).get a (y i)
      let g := pairwise fun i k => act ((p i).get k).get a (offset y i k)
      bindTable g fun l => bindTable f fun h => all3 fun i =>
        transportCost (twice 383 (d.y j) i a*2^256 + combine i h (l i))

@[expose] def interval (d : Jet) (u v : Vertex) :=
  let x := coded 543 d.x
  meet d u v && edges d x.get && state d x.get && transport d

end SJSUReplay.Ten
