/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.PackedWitness
public import Init.Data.Nat.Sqrt.Basic
public import Init.Data.Rat

/-!
# Heliocentric energy at a mesh node

Lengths are in AU and velocities here have already been divided by 32.
A candidate for the reciprocal radius is tested by squaring. Its
construction by integer square root need not be trusted.
-/
@[expose] public section
namespace SS9L.AxisRead
open SS9.Wide SS9.Bands

/-- Reference semimajor axes in thousandths of an AU. -/
def reference : Nat → Nat
  | 0 => 387
  | 1 => 723
  | 2 => 1000
  | 3 => 1524
  | 4 => 5203
  | 5 => 9553
  | 6 => 19220
  | 7 => 30115
  | _ => 39485

def component (v : Node) (i f a : Nat) : Rat :=
  (v.state (27*f + (3*i+a)) : Rat) / fine

def square (v : Node) (i f : Nat) : Rat :=
  component v i f 0 ^ 2 + (component v i f 1 ^ 2 + component v i f 2 ^ 2)

def mass (i : Nat) : Rat :=
  ((solarNum:Rat) / solarDen) * (1 + (weight i:Rat) / denom)

def reciprocal (q : Rat) : Rat :=
  (Nat.sqrt ((2^112*q.den) / q.num.toNat) : Rat) / 2^56

def size (v : Node) (i : Nat) : Bool :=
  let q := square v i 0
  let b := reciprocal q
  let e := 2*b - square v i 1 / mass i
  every (fun a ↦ decide (-(2:Rat) ≤ component v i 1 a ∧ component v i 1 a ≤ 2)) 3 &&
    decide (0 < b ∧ b ≤ 4 ∧
      -(1/10^14) ≤ q*b^2-1 ∧ q*b^2-1 ≤ 1/10^14 ∧
      980 ≤ e * reference i ∧ e * reference i ≤ 1020)

def test (v : Node) := every (size v) 9

end SS9L.AxisRead
end
