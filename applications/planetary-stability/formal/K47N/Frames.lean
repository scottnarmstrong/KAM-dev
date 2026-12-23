/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Dense

/-!
# An exact product row at a time for the inverse test

The 24 signed coefficients in a row have 128 bits before widening.
We reserve 320 bits for each entry of the product with the inverse.
-/
@[expose] public section
namespace K47N.Frames
open K47 K47.Log K47.Packed K47N.Shared

@[noinline] def row (x : Nat) : Int :=
  let v := Spread.wide 24 128 320 (x % 2^(128*24))
  (v:Int) - Spread.baseline 24 320 Join.bias

def norm (x : Int) : Int := Digits.measure 160 24 x

def rowError (inverse : Join.Rows) (rows : Nat → Int) (i : Nat) :=
  let product := Join.sumTo (fun k ↦ Join.elem inverse i k * rows k) 24
  norm (((coarse:Int)^2 * 2^(320*i)) - product)

@[noinline] def frame (v : Node) : Bool :=
  let f := store 24 (fun i ↦ row (v.frame i))
  every (fun i ↦
    decide (100 * norm (f.read i) ≤ 300 * (coarse:Int)) &&
    decide (norm (row (v.inverse i)) ≤ 14999990 * (coarse:Int)) &&
    decide (10^8 * rowError v.inverse f.read i ≤ 6 * (coarse:Int)^2)) 24

def test (p : Piece) (v w : Node) : Bool :=
  frame w && Bits.positions p v w && Bits.fields p && Dense.columns p v w

end K47N.Frames
end
