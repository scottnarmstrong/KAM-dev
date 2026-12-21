/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Witness
public import SJSUFull.Quadratic.FourBody
import Mathlib.Tactic.NormNum

/-!
Reduction of the two-sided four-body assertion to one finite rational
test per proposed trace. The radius is in heliocentric position and
velocity coordinates, in AU and Julian years for the prescribed model.
No success of the eight million segment checks is assumed by Lean.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords
open SJSURational SJSURational.Planar SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarBridge

structure Entry (a : Witness) (x : Point 2) (ρ : ℚ) : Prop where
  trace : a.Tests
  initial : (a.node 0).point.z = x
  radius : 0 ≤ a.r 0
  factor : Scalar.rate (a.node 0) (a.r 0) < 1
  bound : (a.node 0).C*(ρ+1/2^160)+(a.node 0).C*((a.node 0).H*(a.r 0)^2) ≤ a.r 0

@[expose] def Test (ρ : ℚ) :=
  ∃ a b : Witness, Entry a epoch ρ ∧ Entry b (reversePoint epoch) ρ

theorem Entry.sound {a : Witness} {x : Point 2} {ρ : ℚ} (h : Entry a x ρ) :
    SJSUQuadratic.Planar.Computed a.trace (readPoint x) ρ := by
  refine ⟨h.trace.sound,congrArg readPoint h.initial,Rat.cast_nonneg.mpr h.radius,?_,?_⟩
  · have hh := (Rat.cast_lt (K := ℝ)).mpr h.factor
    rw [Scalar.cast_rate,Rat.cast_one] at hh
    exact hh
  have hh := (Rat.cast_le (K := ℝ)).mpr h.bound
  push_cast at hh
  exact hh

variable {ρ : ℚ}

theorem Test.sound (h : Test ρ) : SJSUQuadratic.Planar.Computation ρ := by
  obtain ⟨a,b,ha,hb⟩ := h
  have f := ha.sound
  have g := hb.sound
  rw [starting] at f
  rw [reverse_read,starting] at g
  exact ⟨_,_,f,g⟩

theorem physical (h : Test ρ) {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-center‖ ≤ (ρ:ℝ)) : FullMillion z :=
  SJSUQuadratic.Planar.physicalBox h.sound hx

theorem canonical (h : Test ρ) {δ : ℝ} (hd : 139*δ+1/10^23 ≤ (ρ:ℝ))
    {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ δ) : FullMillion z :=
  SJSUQuadratic.Planar.canonicalBox h.sound hd hx

theorem exactOrbit (h : Test ρ) (hr : 0 ≤ ρ) :
    FullMillion (fromPhysical l ν c center) :=
  SJSUQuadratic.Planar.exactOrbit h.sound (Rat.cast_nonneg.mpr hr)

end SJSUQuadratic.Finite
end
