/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Dense

/-!
# An exact product row at a time for the inverse test

The 54 signed coefficients in a row have 128 bits before widening.
We reserve 320 bits for each entry of the product with the inverse.
-/
@[expose] public section
namespace SS9L.Frames
open SS9 SS9.Bands SS9.Wide SS9L.Shared

@[noinline] def row (x : Nat) : Int :=
  let v := Spread.wide 54 128 320 (x % 2^(128*54))
  (v:Int) - Spread.baseline 54 320 Join.bias

def norm (x : Int) : Int := Digits.measure 160 54 x

def rowError (inverse : Join.Rows) (rows : Nat → Int) (i : Nat) :=
  let product := Join.sumTo (fun k ↦ Join.elem inverse i k * rows k) 54
  norm (((coarse:Int)^2 * 2^(320*i)) - product)

@[noinline] def frame (v : Node) : Bool :=
  let f := store 54 (fun i ↦ row (v.frame i))
  every (fun i ↦
    decide (100 * norm (f.read i) ≤ 220 * (coarse:Int)) &&
    decide (norm (row (v.inverse i)) ≤ 649995000 * (coarse:Int)) &&
    decide (10^6 * rowError v.inverse f.read i ≤ 6 * (coarse:Int)^2)) 54

def test (p : Piece) (v w : Node) : Bool :=
  frame w && Bits.positions p v w && Bits.fields p && Dense.columns p v w

end SS9L.Frames
end
