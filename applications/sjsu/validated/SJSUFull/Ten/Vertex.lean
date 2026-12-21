/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Node

/-! Vertex caps and observation windows for the longer interval. -/

public section
namespace SJSUReplay.Ten

@[expose] def limitsAt (a b e f : Nat) : PlanarSummary.Range × PlanarSummary.Range :=
  (⟨2^48*10000/b,2^48*10000/a⟩,⟨2^48*e^2/10^8,2^48*f^2/10^8⟩)

@[expose] def windows : Body → PlanarSummary.Range × PlanarSummary.Range :=
  three (limitsAt 51995 52065 256 624) (limitsAt 95060 95990 66 904)
    (limitsAt 190910 193390 21 679)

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
  inGrid (windows i).1 y.a &&
  inGrid (windows i).2 y.e

@[expose] def vertex (v : Vertex) : Bool :=
  decide (v.b ≤ 6*2^96) && decide (v.p ≤ 110000000*2^32) &&
  invertible v && all3 fun i => observation v.z i (v.obs i)

@[expose] def origin (rev : Bool) (v : Vertex) :=
  all12 fun i => decide (v.z i = initial rev i)

@[expose] def nearby (a b : Vertex) : Bool :=
  all12 fun i => decide ((a.z i-b.z i).natAbs ≤ 2^50) &&
    all12 fun j => decide ((a.f i j-b.f i j).natAbs ≤ 2^40)

end SJSUReplay.Ten
