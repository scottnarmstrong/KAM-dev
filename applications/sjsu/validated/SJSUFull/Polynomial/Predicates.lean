/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Lanes

/-! Signed integer tests on a planar quarter-year Taylor step. -/

public section
namespace SJSUPacked

@[expose] def diffAux (k : Int) : List Int → List Int
  | [] => []
  | a :: xs => k*a :: diffAux (k+1) xs

@[expose] def derivative (c : List Int) : List Int := diffAux 1 c.tail

@[expose] def checked (c : List Int) (n bits : Nat) : Bool :=
  c.length == n+1 && c.all (fun a => decide (a.natAbs ≤ 2^bits))

@[expose] def next (c : List Int) : Int := c.foldr (fun a z => a + z/4) 0

/-- Initial coefficients and the two signed-grid Horner endpoint values.
This sample is forward in physical time. -/
@[expose] def joined (c : List Int) (n bits : Nat) (a b u v : Int) : Bool :=
  checked c n bits && (c[0]? == some a) && (c[1]? == some b) &&
    next c == u && next (derivative c) == v

/-- S is an exact square at scale 2^320. W is a proposed scalar at 2^160.
The derivative identity has degree at most 219 with scale 2^480.
The initial algebraic test compares squares at scale 2^1280. -/
@[expose] def radial (S Sp W Wp S0 W0 gm : Int) (star : Bool) : Bool :=
  let lower : Int := if star then 22 else 10
  let cap := if star then S0.toNat / 4 else (3*S0.toNat)/2
  decide (lower * 2^320 < S0) && decide (S0 ≤ 1024*2^320) &&
  lanes (S-S0) 148 cap 1 && decide (0 < W0) &&
  decide ((S0^3 * W0^2 - gm^2 * 2^960).natAbs ≤ 2^(1280-126)) &&
  bound (2*S*Wp + 3*Sp*W) 219 (480-122)

@[expose] def jacobian (S W J U : Int) : Bool :=
  bound (S*J * 2^64 - W*U) 220 (480-72)

@[expose] def state (ddx g : Int) : Bool :=
  bound (ddx*2^320 + g) 146 (480-120)

@[expose] def variation (ddy g : Int) : Bool :=
  bound (ddy*2^256 + g) 86 (352-64)

@[expose] def dotColumn (P : List Int) (F : List (List Int)) (j : Nat) : Int :=
  (List.zipWith (fun p r => p * (r[j]?.getD 0)) P F).sum

@[expose] def smallFrame (F : List (List Int)) : Bool :=
  (F.length == 12) && F.all (fun r => (r.length == 12) &&
    decide ((r.map Int.natAbs).sum ≤ 6*2^96))

/-- The product with the full 96-bit frame uses scale 2^128.
P is a candidate inverse rounded at 32 fractional bits. -/
@[expose] def inverseRow (i : Nat) (P : List Int) (F : List (List Int)) : Bool :=
  (P.length == 12) && decide ((P.map Int.natAbs).sum ≤ 11000000*2^32) &&
  decide (((List.range 12).map (fun j =>
    ((if i == j then (2: Int)^128 else 0) - dotColumn P F j).natAbs)).sum ≤ 2^116)

@[expose] def entry (F : List (List Int)) (a b : Nat) : Int :=
  (F[a]?.getD [])[b]?.getD 0

end SJSUPacked
