/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Core

/-! Local vertex tests for inverse residuals and heliocentric osculating elements. -/

public section
namespace SJSUReplay
open PlanarSummary

@[expose] def sum2 {α : Type} [Add α] (f : Axis → α) := f 0 + f 1
@[expose] def sum3 {α : Type} [Add α] (f : Body → α) := f 0 + f 1 + f 2
@[expose] def sum12 {α : Type} [Add α] (f : Slot → α) :=
  sum2 fun r => sum3 fun i => sum2 fun a => f (r,i,a)

@[expose] def norm (z : Point) := sum12 fun i => (z i).natAbs

@[expose] def residual (v : Vertex) (i j : Slot) : Int :=
  (if i = j then 2^128 else 0) - sum12 fun k => v.inv i k * v.f k j

@[expose] def invertible (v : Vertex) :=
  all12 fun i =>
    decide (norm (v.f i) ≤ v.b ∧ norm (v.inv i) ≤ v.p ∧ norm (residual v i) ≤ 2^116)

@[expose] def inGrid (g : PlanarSummary.Range) (a : Int) :=
  decide ((g.low : Int)*2^48 ≤ a ∧ a ≤ ((g.high : Int)+1)*2^48)

@[expose] def distance (z : Point) (b : Axis) (i : Body) :=
  z (b,i,0) ^ 2 + z (b,i,1) ^ 2

@[expose] def inner (z : Point) (i : Body) :=
  z (0,i,0)*z (1,i,0) + z (0,i,1)*z (1,i,1)

@[expose] def small (x y : Int) := decide ((x.natAbs : Int)*10^15 ≤ y)

@[expose] def observation (z : Point) (i : Body) (y : Reading) :=
  let Z : Int := 2^160
  let U := Z*Z
  let D : Int := 2^96
  let q := distance z 0 i
  let v := distance z 1 i
  let g := solar * (Z + mass i)
  decide (16*U ≤ q ∧ q ≤ 1089*U) && decide (v ≤ 49*U) &&
  decide (0 ≤ y.w ∧ y.w ≤ D) && decide (0 ≤ y.a ∧ y.a ≤ D) &&
  decide (0 ≤ y.e ∧ y.e ≤ D) && small (q*y.w^2-U*D^2) (U*D^2) &&
  small (g*(y.a-2*y.w)+v*D) (U*D) &&
  small (g*(y.e-D)*U+(q*v-inner z i^2)*y.a) (U^2*D) &&
  inGrid (three both.aj both.asat both.au i) y.a &&
  inGrid (three both.ej both.esat both.eu i) y.e

@[expose] def vertex (v : Vertex) : Bool :=
  decide (v.b ≤ 6*2^96) && decide (v.p ≤ 11000000*2^32) &&
  invertible v && all3 fun i => observation v.z i (v.obs i)

@[expose] def starts (v : Vertex) (z : Point) (s : Summary) : Bool :=
  vertex v && decide (v.p ≤ s.peakStart) && all12 fun i => decide (v.z i = z i)

end SJSUReplay
