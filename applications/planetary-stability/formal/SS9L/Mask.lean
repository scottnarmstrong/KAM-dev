/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Digits
public import SS9L.PackedWitness

/-!
# A sufficient coefficient bound from one mask

The biased digits must fit between zero and twice the allowance
minus one. If the bound is too conservative, use the exact norm.
-/
@[expose] public section
namespace SS9L.Mask
open SS9.Wide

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
  accept w 160 76 (2^180) (coarse*coarse*denom) 2 (10^19)

@[noinline] def acceleration (w : Word) : Bool :=
  accept w 288 136 (2^241) (fine*fine*denom) 3 (10^39)

@[noinline] def tide (w : Word) (m j : Nat) : Bool :=
  if j = 9 then accept w 288 205 (2^399) (fine^3) m (10^22)
  else accept w 288 205 (2^405) (fine^3) m (10^20)

end SS9L.Mask
end
