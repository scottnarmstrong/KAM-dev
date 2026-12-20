/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Distances
public import SJSUFull.Bridge.PlanarTransfer
public import SJSUFull.Bridge.SpatialTransfer
public import KAM.Planetary.Newtonian.Reconstruction
public import KAM.Planetary.Spatial.Newton

/-! Reconstruction and explicit distances for the four point masses. -/
public section
noncomputable section
namespace SJSUAnalysis
open Set KAM.Planetary
open SJSUAnalysis.Canonical SJSUAnalysis.Orbital

variable {l μ a b : ℝ} {ν c : Fin 3 → ℝ} {box : Fin 3 → Band} {f : Floors}

namespace PlanarBridge

@[expose] def FourBody (ν : Fin 3 → ℝ) (μ : ℝ) (z₀ : KAM.Planetary.Phase (3*2))
    (a b : ℝ) (box : Fin 3 → Band) (f : Floors) : Prop :=
  ∃ z, z 0 = z₀ ∧ IsMovingSolutionOn ν μ (Icc a b) z ∧ MovingUniqueOn ν μ (Icc a b) z ∧
    IsNewtonSolutionOn (actualMasses 1 ν μ) (Icc a b)
      (fun t ↦ barycentricPositions 1 ν μ (z t).1)
      (fun t ↦ barycentricVelocities 1 ν μ (z t).2) ∧
    ∀ t ∈ Icc a b, Elements ν μ box (z t) ∧
      Orbital.Distances f (barycentricPositions 1 ν μ (z t).1)

theorem reconstruct {z₀ : KAM.Planetary.Phase (3*2)} (h : Scaling l μ ν c)
    (hf : Clearances f box) (p : ProjectResult ν μ z₀ a b box) :
    FourBody ν μ z₀ a b box f := by
  obtain ⟨z,ini,dz,unique,all⟩ := p
  refine ⟨z,ini,dz,unique,isNewtonSolutionOn_of_isMovingSolutionOn h.positive h.small.le dz,?_⟩
  intro t ht
  refine ⟨all t ht,hf.hold ?_⟩
  intro i
  rw [barycentricPositions_succ_sub_zero]
  exact (all t ht i).2.2

end PlanarBridge

namespace SpatialBridge
open KAM.Planetary.Spatial

@[expose] def FourBody (ν : Fin 3 → ℝ) (μ : ℝ) (z₀ : KAM.Planetary.Phase (3*3))
    (a b : ℝ) (box : Fin 3 → Band) (f : Floors) : Prop :=
  ∃ z, z 0 = z₀ ∧ IsSpatialMovingSolutionOn ν μ (Icc a b) z ∧
    SpatialMovingUniqueOn ν μ (Icc a b) z ∧
    IsSpatialNewtonSolutionOn (spatialMasses ν μ) (Icc a b)
      (fun t ↦ spatialBarycentricPositions ν μ (z t).1)
      (fun t ↦ spatialBarycentricVelocities ν μ (z t).2) ∧
    ∀ t ∈ Icc a b, Elements ν μ box (z t) ∧
      Orbital.Distances f (spatialBarycentricPositions ν μ (z t).1)

theorem reconstruct {z₀ : KAM.Planetary.Phase (3*3)} (h : Scaling l μ ν c)
    (hf : Clearances f box) (p : ProjectResult ν μ z₀ a b box) :
    FourBody ν μ z₀ a b box f := by
  obtain ⟨z,ini,dz,unique,all⟩ := p
  refine ⟨z,ini,dz,unique,
    isSpatialNewtonSolutionOn_of_isSpatialMovingSolutionOn h.positive h.small.le dz,?_⟩
  intro t ht
  refine ⟨all t ht,hf.hold ?_⟩
  intro i
  rw [spatialBarycentricPositions_succ_sub_zero]
  exact (all t ht i).2.2

end SpatialBridge
end SJSUAnalysis
end
