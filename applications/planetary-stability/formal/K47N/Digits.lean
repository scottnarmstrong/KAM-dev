/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.Packed

/-!
# Parallel absolute value and sum of signed digits

The digit base B is 2^(2k) and b is half of B. Masking the signs
and splitting each magnitude into two k-bit halves allows summation
by two remainders without carries between the digits.
-/
@[expose] public section
namespace K47N.Digits

def ones (B n : Nat) := (B^n-1)/(B-1)

def unsigned (b n : Nat) (x : Int) : Nat :=
  let mark := b * ones (2*b) n
  let v := ((x + mark) % ((2*b)^n:Nat)).toNat
  let flags := (v &&& mark)/b
  let take := v &&& (flags*(b-1))
  2*take + mark - v

def sumHalves (c n z : Nat) : Nat :=
  let B := c*c
  let bottom := z &&& (ones B n * (c-1))
  let top := (z-bottom)/c
  bottom % (B-1) + c*(top % (B-1))

@[noinline] def measure (k n : Nat) (x : Int) : Nat :=
  let b := 2^(2*k-1)
  if n < 2^k then sumHalves (2^k) n (unsigned b n x)
  else K47.Packed.mass b n x

def size (k : Nat) (a : K47.Packed.Word) : Nat := measure k a.length a.code

def le (a : K47.Packed.Word) (k d m n : Nat) : Bool :=
  decide (a.bound < 2^(2*k-1)) && decide (size k a * n ≤ m*d)

def lower (k : Nat) (a : K47.Packed.Word) : Int :=
  let v := K47.Packed.low (2^(2*k-1)) a.code
  v + v.natAbs - size k a

end K47N.Digits
end
