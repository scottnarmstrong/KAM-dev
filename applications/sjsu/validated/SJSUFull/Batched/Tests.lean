/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Batched.Arithmetic

/-!
Interval verification with signed coefficients grouped in fours. Reuse the
symmetric matrix formulas, digit tests, bounds and decoder without modification.
-/

public section
namespace SJSUReplay.Batched
open SJSUPacked (derivative)
open Symmetric (Tests Tri upper applyTri)

@[expose] def second (l : Nat) (x : Track) (i : Body) (a : Axis) :=
  acc l 1 (x i a).tail.tail

@[expose] def coded (l : Nat) (x : Track) : Saved Fields :=
  let c := tab3 fun i => tab2 fun a => pack l (x i a)
  bindTable c fun g => ⟨fun i => (g i).get,6⟩

variable (q : Tests)

@[expose, inline] def rad (sq w : Int) (r : Edge) (star : Bool) :=
  let s := pack q.width r.s
  let a := r.s[0]?.getD 0
  let b := r.w[0]?.getD 0
  let cap := if star then a.toNat/4 else (3*a.toNat)/2
  SJSUColumns.boundedCoefficients r.s 160 330 &&
    SJSUColumns.boundedCoefficients r.w 78 q.coefficientBits &&
  decide ((if star then 22 else 10 : Int)*2^320 < a) &&
  decide (a ≤ 1024*2^320) && Ten.shortLanes (pack 895 r.s-a) cap &&
  q.squareTest (s-sq) &&
  decide ((a^3*b^2-solar^2*q.solarScale).natAbs ≤ q.initialBound) && decide (0 < b) &&
  q.radialTest (2*s*pack q.width (derivative r.w)+3*pack q.width (derivative r.s)*w)

@[expose] def edge (d : Pair) (r : Edge) (star : Bool) : Bool :=
  let xx := d 0 * d 0
  let xy := d 0 * d 1
  let yy := d 1 * d 1
  let s := xx + yy
  let w := pack q.width r.w
  let check := fun i k fac =>
    SJSUColumns.boundedCoefficients (r.j i k) 46 99 &&
    q.matrixTest (s*pack q.width (r.j i k)*q.jacobianScale - w*fac)
  rad q s w r star && check 0 0 (s-3*xx) && check 0 1 (-3*xy) && check 1 1 (s-3*yy)

@[expose] def edges (d : Jet) (x : Fields) :=
  all3 (fun i => edge q (x i) (d.sun i) true) &&
  all3 fun i => all3 fun k => decide (k ≤ i) || edge q (offset x i k) (d.pair i k) false

@[expose] def state (d : Jet) (x : Fields) :=
  all2 fun a =>
    let f := tab3 fun i => pack q.width (d.sun i).w * x i a
    let g := pairwise fun i k => pack q.width (d.pair i k).w * (x i a - x k a)
    bindTable g fun l => bindTable f fun h => all3 fun i =>
      q.stateTest (second q.width d.x i a*q.stateScale + combine i h (l i))

@[expose, noinline] def tri (r : Edge) : Tri :=
  let xy := pack 383 (r.j 0 1)
  ⟨pack 383 (r.j 0 0)-xy,xy,pack 383 (r.j 1 1)-xy⟩

@[expose] def transport (test : Int → Bool) (d : Jet) :=
  let sun := tab3 fun i => tri (d.sun i)
  let pair := upper fun i k => tri (d.pair i k)
  bindTable sun fun s => bindTable pair fun p => all12 fun j =>
    bindTable (coded 383 (d.y j)) fun y =>
    let f := tab3 fun i => applyTri (s i) (y i)
    let g := upper fun i k => applyTri (p i k) (offset y i k)
    bindTable g fun l => bindTable f fun h => all2 fun a =>
      bindTable (pairwise fun i k => (l i k).get a) fun u => all3 fun i =>
        test (second 383 (d.y j) i a*2^256 + combine i (fun k => (h k).get a) (u i))

@[expose] def interval (d : Jet) (u v : Vertex) :=
  let x := coded q.width d.x
  Symmetric.meet d u v && edges q d x.get && state q d x.get && transport q.frameTest d

end SJSUReplay.Batched

namespace SJSUFeed.Batched
open SJSUReplay
open SJSUReplay.Batched (interval)

@[expose] def ten : Rules := { SJSUFeed.ten with interval := interval SJSUReplay.Symmetric.ten }

@[expose] def long (p : Giga.Plan) : Rules :=
  { SJSUFeed.long p with interval := interval SJSUReplay.Symmetric.long }

@[expose] def tenGyr : Rules :=
  { SJSUFeed.tenGyr with
    interval := fun d => interval SJSUReplay.Symmetric.tenGyr (TenGyr.upgrade d) }

end SJSUFeed.Batched
