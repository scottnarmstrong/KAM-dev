/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.TenGyr.Rules

/-! Equivalent interval tests for all four long designs. Fuse the derivative
calculations, reuse the symmetric matrix entries and shorten the digit sum
when a magnitude check proves that the upper digits vanish. No changes to
the vertex tests, tolerances, coefficient bounds or joins are needed. -/
public section
namespace SJSUReplay.Symmetric
open SJSUPacked (derivative base ones)

/-- Evaluate the derivative at the right boundary in one pass. -/
@[expose] def slope (k u : Int) : List Int → Int
  | [] => u
  | a::xs => slope (k+1) (4*u+k*a) xs

@[expose] def closeSlope (c : List Int) (z : Int) : Bool :=
  let v := 4^c.tail.length
  decide (((4*slope 1 0 c.tail-z*v).natAbs : Int) ≤ 2*v)

@[expose] def meeting (x : Track) (n b : Nat) (u v : Point) :=
  all3 fun i => all2 fun a =>
    let c := x i a
    SJSUColumns.boundedCoefficients c n b &&
      (c[0]? == some (u (0,i,a))) && (c[1]? == some (u (1,i,a))) &&
      SJSUReplay.close c (v (0,i,a)) && closeSlope c (v (1,i,a))

@[expose] def meet (d : Jet) (u v : Vertex) :=
  meeting d.x 80 165 u.z v.z &&
    all12 fun j => meeting (d.y j) 48 99 (fun i => u.f i j) (fun i => v.f i j)

/-- Encode the second derivative without building two intermediate lists. -/
@[expose] def acceleration (w : Nat) (k : Int) : List Int → Int
  | [] => 0
  | a::xs => k*((k+1)*a) + (acceleration w (k+1) xs <<< (w+1))

@[expose] def second (l : Nat) (x : Track) (i : Body) (a : Axis) :=
  acceleration l 1 (x i a).tail.tail

@[expose, inline] def narrow (l k : Nat) (a : Int) (n e num den : Nat) : Bool :=
  if a.natAbs ≤ (Radix.half l - 1)*Radix.radix l ^ k then
    weighted l a k e num den
  else
    weighted l a n e num den


/-- The five functions have separate declarations so compiled code can
reuse the constant masks for all intervals on a path. -/
structure Tests where
  width : Nat
  coefficientBits : Nat
  solarScale : Int
  initialBound : Nat
  jacobianScale : Int
  stateScale : Int
  squareTest : Int → Bool
  radialTest : Int → Bool
  matrixTest : Int → Bool
  stateTest : Int → Bool
  frameTest : Int → Bool

@[expose, noinline] def tenSquare (p : Int) := narrow 543 111 p 160 320 6 (10^42)
@[expose, noinline] def tenRadial (p : Int) := narrow 543 111 p 237 480 9 (10^39)
@[expose, noinline] def tenMatrix (p : Int) := narrow 543 143 p 238 480 7 (10^22)
@[expose, noinline] def tenState (p : Int) := narrow 543 111 p 158 480 4 (10^42)
@[expose, noinline] def tenFrame (p : Int) := narrow 383 63 p 94 352 49 (10^21)

@[expose] def ten : Tests :=
  ⟨543,162,2^960,2^(1280-128),2^64,2^320,
   tenSquare,tenRadial,tenMatrix,tenState,tenFrame⟩

@[expose, noinline] def longSquare (p : Int) := narrow 543 111 p 160 320 3 (10^46)
@[expose, noinline] def longRadial (p : Int) := narrow 543 111 p 237 480 4 (10^44)
@[expose, noinline] def longMatrix (p : Int) := narrow 543 143 p 238 480 3 (10^24)
@[expose, noinline] def longState (p : Int) := narrow 543 111 p 158 480 1 (10^45)
@[expose, noinline] def longFrame (p : Int) := narrow 383 63 p 94 352 3 (10^23)

@[expose] def long : Tests :=
  ⟨543,162,2^960,2^(1280-138),2^64,2^320,
   longSquare,longRadial,longMatrix,longState,longFrame⟩

@[expose, noinline] def tenGyrSquare (p : Int) := narrow 607 111 p 160 320 1 (10^52)
@[expose, noinline] def tenGyrRadial (p : Int) := narrow 607 111 p 237 512 2 (10^48)
@[expose, noinline] def tenGyrMatrix (p : Int) := narrow 607 143 p 238 512 4 (10^25)
@[expose, noinline] def tenGyrState (p : Int) := narrow 607 111 p 158 512 1 (10^46)
@[expose, noinline] def tenGyrFrame (p : Int) := narrow 383 63 p 94 352 1 (10^24)

@[expose] def tenGyr : Tests :=
  ⟨607,194,2^1024,2^(1344-155),2^96,2^352,
   tenGyrSquare,tenGyrRadial,tenGyrMatrix,tenGyrState,tenGyrFrame⟩

variable (q : Tests)

@[expose, inline] def rad (sq w : Int) (r : Edge) (star : Bool) :=
  let s := encode q.width r.s
  let a := r.s[0]?.getD 0
  let b := r.w[0]?.getD 0
  let cap := if star then a.toNat/4 else (3*a.toNat)/2
  SJSUColumns.boundedCoefficients r.s 160 330 &&
    SJSUColumns.boundedCoefficients r.w 78 q.coefficientBits &&
  decide ((if star then 22 else 10 : Int)*2^320 < a) &&
  decide (a ≤ 1024*2^320) && Ten.shortLanes (encode 895 r.s-a) cap &&
  q.squareTest (s-sq) &&
  decide ((a^3*b^2-solar^2*q.solarScale).natAbs ≤ q.initialBound) && decide (0 < b) &&
  q.radialTest (2*s*encode q.width (derivative r.w)+3*encode q.width (derivative r.s)*w)

@[expose] def edge (d : Pair) (r : Edge) (star : Bool) : Bool :=
  let xx := d 0 * d 0
  let xy := d 0 * d 1
  let yy := d 1 * d 1
  let s := xx + yy
  let w := encode q.width r.w
  let check := fun i k fac =>
    SJSUColumns.boundedCoefficients (r.j i k) 46 99 &&
    q.matrixTest (s*encode q.width (r.j i k)*q.jacobianScale - w*fac)
  rad q s w r star && check 0 0 (s-3*xx) && check 0 1 (-3*xy) && check 1 1 (s-3*yy)

@[expose] def edges (d : Jet) (x : Fields) :=
  all3 (fun i => edge q (x i) (d.sun i) true) &&
  all3 fun i => all3 fun k => decide (k ≤ i) || edge q (offset x i k) (d.pair i k) false

@[expose] def state (d : Jet) (x : Fields) :=
  all2 fun a =>
    let f := tab3 fun i => encode q.width (d.sun i).w * x i a
    let g := pairwise fun i k => encode q.width (d.pair i k).w * (x i a - x k a)
    bindTable g fun l => bindTable f fun h => all3 fun i =>
      q.stateTest (second q.width d.x i a*q.stateScale + combine i h (l i))

/-- Three products suffice for a symmetric two by two matrix. -/
structure Tri where
  a : Int
  b : Int
  c : Int

@[expose, noinline] def tri (r : Edge) : Tri :=
  let xy := encode 383 (r.j 0 1)
  ⟨encode 383 (r.j 0 0)-xy,xy,encode 383 (r.j 1 1)-xy⟩

@[expose, noinline] def applyTri (q : Tri) (z : Pair) : Saved Pair :=
  let mid := q.b * (z 0 + z 1)
  ⟨two (q.a * z 0 + mid) (q.c * z 1 + mid),2⟩

@[expose, noinline] def upper {α : Type} (f : Body → Body → α) : Saved (Body → Body → α) :=
  let a := f 0 1
  let b := f 0 2
  let c := f 1 2
  ⟨three (three a a b) (three a a c) (three b c c),3⟩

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
  meet d u v && edges q d x.get && state q d x.get && transport q.frameTest d

end SJSUReplay.Symmetric

namespace SJSUFeed.Symmetric
open SJSUReplay
open SJSUReplay.Symmetric (interval)

@[expose] def ten : Rules := { SJSUFeed.ten with interval := interval SJSUReplay.Symmetric.ten }

@[expose] def long (p : Giga.Plan) : Rules :=
  { SJSUFeed.long p with interval := interval SJSUReplay.Symmetric.long }

@[expose] def tenGyr : Rules :=
  { SJSUFeed.tenGyr with
    interval := fun d => interval SJSUReplay.Symmetric.tenGyr (TenGyr.upgrade d) }

end SJSUFeed.Symmetric
