/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Digits
public import K47.PackedWitness

/-!
# A sufficient coefficient bound from one mask

The biased digits must fit between zero and twice the allowance
minus one. If the bound is too conservative, use the exact norm.
-/
@[expose] public section
namespace K47N.Mask
open K47.Packed

def fits (x : Int) (bias mask : Nat) : Bool :=
  let v := x + bias
  decide (0 ≤ v) && (v.toNat &&& mask == v.toNat)

@[inline] def quick (w : Word) (k length a d m n : Nat) : Bool :=
  let strip := Digits.ones (2^(2*k)) length
  decide (w.bound < 2^(2*k-1)) && decide (0 < a) && decide (a ≤ 2^(2*k-1)) &&
    w.length == length && decide (length*a*n ≤ m*d) &&
    fits w.code (a*strip) ((2*a-1)*strip)

@[inline] def accept (w : Word) (k length a d m n : Nat) : Bool :=
  quick w k length a d m n || Digits.le w k d m n

@[noinline] def variation (w : Word) : Bool :=
  accept w 160 39 (2^93) coarse 8 1

@[noinline] def linear (w : Word) : Bool :=
  accept w 160 76 (2^183) (coarse*coarse*denom) 2 (10^18)

@[noinline] def acceleration (w : Word) : Bool :=
  accept w 288 136 (2^246) (fine*fine*denom) 1 (10^37)

@[noinline] def tide (w : Word) (m j : Nat) : Bool :=
  if j = 4 then accept w 288 205 (2^402) (fine^3) m (10^21)
  else accept w 288 205 (2^408) (fine^3) m (10^19)

end K47N.Mask
end
