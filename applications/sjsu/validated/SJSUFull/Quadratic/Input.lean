/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Stable
public import SJSUFull.Analysis.Conversion

/-!
Entering the two quadratic charts from a prescribed physical cube.
The two matrices have separate inverse bounds at the epoch.
-/

public section
noncomputable section
namespace SJSUQuadratic.Planar
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords PlanarModel

/-- All tests are numerical conditions on one proposed sequence.
The centers coincide at zero up to the exact reversal of velocities. -/
structure Computed (a : Trace) (z : Phase) (ρ : ℝ) : Prop where
  trace : checks a
  initial : (a.v 0).center = z
  radius : 0 ≤ a.r 0
  factor : Chart.factor (a.C 0) (a.H 0) (a.r 0) < 1
  bound : a.C 0*(ρ+1/2^160)+a.C 0*(a.H 0*(a.r 0)^2) ≤ a.r 0

@[expose] def Computation (ρ : ℝ) :=
  ∃ a b, Computed a stored ρ ∧ Computed b (SJSUAnalysis.flip stored) ρ

theorem Computed.start {a : Trace} {z x₀ : Phase} {ρ : ℝ}
    (h : Computed a z ρ) (hx : ‖x₀-z‖ ≤ ρ+1/2^160) :
    a.Starts x₀ (a.C 0*(ρ+1/2^160)) := by
  refine ⟨h.radius,?_,h.factor,h.bound⟩
  have hh := (Trace.Checked.control h.trace 0 (Nat.zero_le _)).basis
  apply hh.start
  exact mul_le_mul_of_nonneg_left (by rw [← h.initial] at hx; exact hx) hh.C_nonneg

theorem physical {ρ : ℝ} (h : Computation ρ) {x₀ : Phase} (hx : ‖x₀-center‖ ≤ ρ) :
    Stable (l^2) c x₀ (-1000000) 1000000 bands := by
  obtain ⟨a,b,ha,hb⟩ := h
  have hs := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hx initial)
  exact million ha.trace hb.trace (ha.start hs) (hb.start (by rw [flip_dist]; exact hs))

end SJSUQuadratic.Planar
end
