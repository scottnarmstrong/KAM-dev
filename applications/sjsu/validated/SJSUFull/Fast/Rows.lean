/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Masks

/-!
Pack a row of the candidate frame into one integer. Multiplication by
the proposed inverse then takes twelve products per output row.
-/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix SJSUWords

@[expose] def slots : List Slot :=
  [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,2,0),(0,2,1),
   (1,0,0),(1,0,1),(1,1,0),(1,1,1),(1,2,0),(1,2,1)]

@[expose] def packRow (x : Point) : Int :=
  encode 191 (slots.map x)

@[expose] def identity (i : Slot) : Int :=
  (2:Int)^(128+192*ix i)

@[expose] def product (a : Point) (f : Matrix) : Int :=
  sum12 fun k => a k * packRow (f k)

@[expose] def scoreRow (a : Point) (f : Matrix) (i : Slot) :=
  absolute 191 12 (identity i - product a f) % (radix 191-1)

@[expose] def inverseTest (x : Vertex) :=
  all12 fun i => decide (norm (x.f i) ≤ x.b ∧ norm (x.inv i) ≤ x.p ∧
    scoreRow (x.inv i) x.f i ≤ 2^116)

@[expose] def nodeTest (x : Vertex) : Bool :=
  decide (x.b ≤ 6*2^96) && decide (x.p ≤ 11000000*2^32) &&
    inverseTest x && all3 fun i => observation x.z i (x.obs i)

end SJSUFast
