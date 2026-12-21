/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Symmetric.Tests

/-!
Pack four coefficients at a time. Shifting the magnitude avoids converting a large
negative value to and from the predecessor of its absolute value. Test for zero
before shifting so a zero tail remains cheap.
-/

public section
namespace SJSUReplay.Batched

@[expose, inline] def join (s : Nat) (a z : Int) : Int :=
  if z == 0 then a else
    let x : Int := (z.natAbs <<< s : Nat)
    if z < 0 then a-x else a+x

@[expose, inline] def four (s : Nat) (a b c d z : Int) : Int :=
  join (4*s) (join (2*s) (join s a b) (join s c d)) z

@[expose] def pack (w : Nat) : List Int → Int
  | [] => 0
  | a::b::c::d::xs => four (w+1) a b c d (pack w xs)
  | a::b::xs => join (2*(w+1)) (join (w+1) a b) (pack w xs)
  | a::xs => join (w+1) a (pack w xs)

@[expose, inline] def factor (k a : Int) : Int := k*(k+1)*a

@[expose] def acc (w : Nat) (k : Int) : List Int → Int
  | [] => 0
  | a::b::c::d::xs =>
    four (w+1) (factor k a) (factor (k+1) b) (factor (k+2) c) (factor (k+3) d)
      (acc w (k+4) xs)
  | a::b::xs => join (2*(w+1)) (join (w+1) (factor k a) (factor (k+1) b))
      (acc w (k+2) xs)
  | a::xs => join (w+1) (factor k a) (acc w (k+1) xs)

end SJSUReplay.Batched
