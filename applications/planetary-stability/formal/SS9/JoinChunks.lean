/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.JoinTest

/-!
# Decoding a row of the transition matrices

A row holds 54 biased 128-bit entries in low-to-high order. Split the
6,912-bit prefix into 24 hexadecimal chunks of 288 bits, most significant
first. The resulting integer has exactly the representation used by `Join.elem`.
-/

@[expose] public section
namespace SS9.Join.Later

def pack (a b c d e f g h i j k l m n o p q r s t u v w x : Nat) : Nat :=
  let p0 := (a * 2^576 + (b * 2^288 + c))
  let p1 := (d * 2^576 + (e * 2^288 + f))
  let p2 := (g * 2^576 + (h * 2^288 + i))
  let p3 := (j * 2^576 + (k * 2^288 + l))
  let p4 := (m * 2^576 + (n * 2^288 + o))
  let p5 := (p * 2^576 + (q * 2^288 + r))
  let p6 := (s * 2^576 + (t * 2^288 + u))
  let p7 := (v * 2^576 + (w * 2^288 + x))
  let a := (p0 * 2^864 + p1) * 2^1728 + (p2 * 2^864 + p3)
  let b := (p4 * 2^864 + p5) * 2^1728 + (p6 * 2^864 + p7)
  a * 2^3456 + b

end SS9.Join.Later
end
