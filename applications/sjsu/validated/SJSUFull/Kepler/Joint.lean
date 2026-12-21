/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.Kepler
public import SJSUFull.Bridge.FullSJSU

/-!
Physical and LP elements on the same unique moving solution. The proof
only uses the physical bounds already established for that solution.
-/

public section
noncomputable section
namespace SJSULP
open Set SJSUAnalysis SJSUAnalysis.Canonical SJSUAnalysis.Orbital
open SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open KAM.Planetary (actualMasses IsMovingSolutionOn MovingUniqueOn IsNewtonSolutionOn
  barycentricPositions barycentricVelocities)

@[expose] def Joint (z₀ : Phase 2) (a b : ℝ) :=
  ∃ z, z 0 = z₀ ∧ IsMovingSolutionOn ν μ (Icc a b) z ∧ MovingUniqueOn ν μ (Icc a b) z ∧
    IsNewtonSolutionOn (actualMasses 1 ν μ) (Icc a b)
      (fun t ↦ barycentricPositions 1 ν μ (z t).1)
      (fun t ↦ barycentricVelocities 1 ν μ (z t).2) ∧
    ∀ t ∈ Icc a b, PlanarBridge.Elements ν μ bands (z t) ∧ Elements (z t) ∧
      Distances millionFloors (barycentricPositions 1 ν μ (z t).1)

theorem joint {z : Phase 2} {a b : ℝ}
    (h : PlanarBridge.FourBody ν μ z a b bands millionFloors) : Joint z a b := by
  obtain ⟨p,hp,ode,unique,newton,all⟩ := h
  exact ⟨p,hp,ode,unique,newton,
    fun t ht => ⟨(all t ht).1,compare (all t ht).1,(all t ht).2⟩⟩

theorem short : Joint (fromPhysical l ν c center) (-(l/4)) (l/4) :=
  joint PlanarBridge.shortExact

theorem shortBox {z : Phase 2} (hx : ‖z-anchor‖ ≤ 6/10^25) :
    Joint z (-(l/4)) (l/4) :=
  joint (PlanarBridge.shortBox hx)

theorem millionBox (h : SJSUPacked.FullTest) {z : Phase 2} (hx : ‖z-anchor‖ ≤ 7/10^24) :
    Joint z (l*(-1000000)) (l*1000000) :=
  joint (PlanarBridge.fullMillionBox h hx)

end SJSULP
