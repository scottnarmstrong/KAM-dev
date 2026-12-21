/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Link
public import SJSUFull.Quadratic.Scalar
public import SJSUFull.Quadratic.Input
import Mathlib.Tactic.NormNum

/-!
The proposed proof for one sign of time. Only bounded ranges of
indices occur in the tests. In particular the last vertex is tested
even though there is no polynomial leaving it.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords
open SJSURational SJSURational.Planar SJSUAnalysis.PlanarModel

structure Witness where
  node : ℕ → Node
  path : ℕ → Local 2
  table : ℕ → Table
  terms : ℕ → ChartEntry Terms
  sample : ℕ → Fin 3 → Sample
  r : ℕ → ℚ
  R : ℕ → ℚ

namespace Witness

@[expose] def trace (a : Witness) : SJSUQuadratic.Trace where
  v i := (a.node i).chart
  p i := polynomial (a.path i) (a.table i)
  B i := (a.node i).B
  C i := (a.node i).C
  H i := (a.node i).H
  r i := a.r i
  R i := a.R i

structure Tests (a : Witness) : Prop where
  controls : ∀ i, i ≤ 4000000 → (a.node i).Test
  paths : ∀ i, i < 4000000 → Segment (a.path i) (a.table i) (a.terms i)
  joins : ∀ i, i < 4000000 → Link (a.node i) (a.node (i+1)) (a.path i) (a.table i)
  radii : ∀ i, i < 4000000 →
    Scalar.Test (a.node i) (a.node (i+1)) (a.r i) (a.r (i+1)) (a.R i)
  sizes : ∀ i, i ≤ 4000000 →
    (a.node i).B*a.r i + (a.node i).H*(a.r i)^2 ≤ 1/10^7
  observe : ∀ i, i ≤ 4000000 → ∀ j,
    Observed (readings j) (a.node i).point.z j (SJSURational.nominal primary coeff j)
      (a.sample i j)

theorem Tests.sound {a : Witness} (h : a.Tests) : SJSUQuadratic.Planar.checks a.trace := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,
    fun i hi ↦ (h.controls i hi).sound,fun i hi ↦ (h.paths i hi).sound,
    fun i hi ↦ (h.joins i hi).sound _ _,fun i hi ↦ (h.radii i hi).sound,?_,?_,?_⟩
  · intro i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr (h.radii i hi).distance
    rw [Rat.cast_add,Scalar.cast_size,Rat.cast_div,Scalar.cast_cost,Rat.cast_ofNat,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hh
    exact hh
  · intro i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr (h.sizes i hi)
    push_cast at hh
    exact hh
  intro i hi j
  have hh := h.observe i hi j
  exact ⟨_,_,hh.real (closeGM close gravitation (by norm_num [limits]) j),
    hh.inverseGrid.contains,hh.squareGrid.contains⟩

end Witness
end SJSUQuadratic.Finite
end
