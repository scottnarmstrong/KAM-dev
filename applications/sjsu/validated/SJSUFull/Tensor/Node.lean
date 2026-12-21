/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Checks

/-!
The left endpoint of each piece is exact. On the right each stored coefficient
may move by at most 2^52 units of the 96-bit grid after Horner rounding.
The stored row sums count both orders of each mixed pair.
-/

public section
namespace SJSUQuadratic.Tensor
open SJSUReplay SJSUTaylor

abbrev Cell := Slot → Slot → Point

@[expose] def left (z : Mixed) : Cell := fun i j k =>
  let xs := z i j k.2.1 k.2.2
  (if k.1 = 0 then xs else SJSUPacked.derivative xs)[0]?.getD 0

@[expose] def right (z : Mixed) : Cell := fun i j k =>
  let xs := z i j k.2.1 k.2.2
  SJSUPacked.next (if k.1 = 0 then xs else SJSUPacked.derivative xs)

@[expose] def same (u v : Cell) :=
  all12 fun i => all12 fun j => all12 fun k => decide (u i j k = v i j k)

@[expose] def near (u v : Cell) :=
  all12 fun i => all12 fun j => all12 fun k => decide ((u i j k-v i j k).natAbs ≤ 2^52)

@[expose] def totalRow (u : Cell) (k : Slot) :=
  sum12 fun i => sum12 fun j => (u i j k).natAbs

@[expose] def limited (u : Cell) (b : Nat) :=
  all12 fun k => decide (totalRow u k ≤ b)

structure PointData where
  v : Vertex
  z : Cell

structure Limits where
  plan : Giga.Plan
  frame : Nat
  bend : Nat

@[expose] def Limits.good (p : Limits) (u : PointData) :=
  Giga.vertex p.plan u.v && decide (u.v.b ≤ p.frame) && limited u.z p.bend

@[expose] def tight (years : Nat) : Limits :=
  ⟨⟨years/2500,(years/100)*999⟩,5*2^95,2^95⟩

@[expose] def wide : Limits := ⟨Giga.billion,6*2^96,3*2^96⟩

end SJSUQuadratic.Tensor
