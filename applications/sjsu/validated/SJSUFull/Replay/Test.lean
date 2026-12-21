/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Core
public import SJSUFull.Replay.Radix

/-!
Numerical tests for a quarter year. The signed Kronecker substitutions use
544-bit lanes for the force and 384-bit lanes for the variation. The checked
polynomial identities cover the interior as well as both ends of a step.
-/

public section
namespace SJSUReplay
open SJSUPacked

@[expose] def encode (l : Nat) (c : List Int) : Int :=
  c.foldr (fun a z => a + (z <<< (l+1))) 0

@[expose, inline] def weighted (l : Nat) (a : Int) (n e num den : Nat) : Bool :=
  if 2*(n+1) ≤ l then
    decide (Radix.score l (n+1) a * den ≤ 4*(4^(n+1)*2^e*num))
  else
    decide (Radix.slow l (n+1) a * den ≤ 4^(n+1)*2^e*num)

/-- Constant widths let the executable reuse the bias and stripe masks. -/
@[expose, noinline] def jacobianCost (p : Int) := weighted 543 p 220 480 2 (10^19)
@[expose, noinline] def transportCost (p : Int) := weighted 383 p 86 352 9 (10^18)

@[expose] def close (c : List Int) (z : Int) :=
  let p := 4*c.foldl (fun p a => 4*p+a) 0
  decide (((p-z*4^c.length).natAbs : Int) ≤ 2*4^c.length)

@[expose] def meeting (x : Track) (n b : Nat) (u v : Point) :=
  all3 fun i => all2 fun a =>
    let c := x i a
    checked c n b && (c[0]? == some (u (0,i,a))) && (c[1]? == some (u (1,i,a))) &&
      close c (v (0,i,a)) && close (derivative c) (v (1,i,a))

@[expose] def meet (d : Jet) (u v : Vertex) :=
  meeting d.x 74 165 u.z v.z &&
    all12 fun j => meeting (d.y j) 44 99 (fun i => u.f i j) (fun i => v.f i j)

@[expose] def square (d : Pair) := d 0 * d 0 + d 1 * d 1

@[expose] def rad (d : Pair) (r : Edge) (star : Bool) :=
  let s := encode 543 r.s
  let w := encode 543 r.w
  let a := r.s[0]?.getD 0
  let b := r.w[0]?.getD 0
  let cap := if star then a.toNat/4 else (3*a.toNat)/2
  checked r.s 148 330 && checked r.w 72 162 &&
  decide ((if star then 22 else 10 : Int)*2^320 < a) &&
  decide (a ≤ 1024*2^320) && lanes (encode 895 r.s-a) 148 cap 1 &&
  weighted 543 (s-square d) 148 320 15 (10^38) &&
  decide ((a^3*b^2-solar^2*2^960).natAbs ≤ 2^(1280-126)) && decide (0 < b) &&
  weighted 543 (2*s*encode 543 (derivative r.w)+3*encode 543 (derivative r.s)*w) 219 480 2 (10^34)

@[expose] def factor (d : Pair) (i k : Axis) :=
  if i = k then square d - 3*d i*d k else -3*d i*d k

@[expose] def edge (d : Pair) (r : Edge) (star : Bool) : Bool :=
  let s := square d
  let w := encode 543 r.w
  rad d r star &&
    all2 fun i => all2 fun k =>
      decide (k < i) || checked (r.j i k) 42 99 &&
      jacobianCost (s*encode 543 (r.j i k)*2^64 - w*factor d i k)

@[expose] def coded (l : Nat) (x : Track) : Saved Fields :=
  let c := tab3 fun i => tab2 fun a => encode l (x i a)
  bindTable c fun g => ⟨fun i => (g i).get,6⟩

@[expose] def offset (x : Fields) (i k : Body) : Pair :=
  fun a => x i a - x k a

@[expose] def edges (d : Jet) (x : Fields) :=
  all3 (fun i => edge (x i) (d.sun i) true) &&
  all3 fun i => all3 fun k => decide (k ≤ i) || edge (offset x i k) (d.pair i k) false

@[expose] def combine (i : Body) (f g : Body → Int) :=
  let k := if i = 0 then 1 else 0
  let l := if i = 2 then 1 else 2
  f i*2^160 + f 0*mass 0 + f 1*mass 1 + f 2*mass 2 + g k*mass k + g l*mass l

@[expose] def twice (l : Nat) (x : Track) (i : Body) (a : Axis) :=
  encode l (derivative (derivative (x i a)))

@[expose] def state (d : Jet) (x : Fields) :=
  all2 fun a =>
    let f := tab3 fun i => encode 543 (d.sun i).w * x i a
    let g := pairwise fun i k => encode 543 (d.pair i k).w * (x i a - x k a)
    bindTable g fun l => bindTable f fun h => all3 fun i =>
      weighted 543 (twice 543 d.x i a*2^320 + combine i h (l i)) 146 480 5 (10^34)

abbrev Tensor := Axis → Pair

@[expose] def tensor (r : Edge) : Saved Tensor :=
  let t := tab2 fun a => tab2 fun b => encode 383 (r.j a b)
  bindTable t fun g => ⟨fun a => (g a).get,4⟩

@[expose] def act (t : Tensor) (a : Axis) (z : Pair) := t a 0 * z 0 + t a 1 * z 1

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

end SJSUReplay
