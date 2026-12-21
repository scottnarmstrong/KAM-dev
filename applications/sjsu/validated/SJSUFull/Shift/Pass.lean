/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Windows
public import SJSUFull.Analysis.Measured
public import SJSUFull.Analysis.Solar
import Mathlib.Tactic.Linarith

/-! From the measured calculations to the bounds for all eligible starts. -/

public section
noncomputable section
namespace SJSUShift
open SJSUAnalysis SJSUAnalysis.Orbital

variable {d T n : ℕ} {a : Tolerances} {κ L ε D V R ρ u Z s : ℝ} {c m : Fin 3 → ℝ}
variable {v : ℕ → Vertex (Configuration d)} {j : ℕ → PathData d}
variable {z : State d} {B C : ℕ → ℝ} {node box : Fin 3 → Band}

theorem Range.jumps (h : Range T n s ε D (2*u) V) :
    Jumps (limit T) (fun _ ↦ 2*u) (fun _ ↦ V) := by
  refine ⟨fun _ ↦ h.precision.positions.1,fun _ ↦ ?_,fun _ ↦ h.precision.frames.1,
    fun _ ↦ h.frame, fun _ ↦ h.inverse⟩
  linarith only [h.precision.positions.2,h.tiny,h.scale.pow.1]

theorem Range.plans (h : Range T n s ε D (2*u) V) (k : ℕ) :
    Plans n k ε D 1 (limit T) (fun _ ↦ 2*u) (fun _ ↦ V) (ramp s) (ramp s) (initial s) := by
  have p : Plan n ε D 1 (limit T) (fun _ ↦ 2*u) (fun _ ↦ V) (ramp s) := by
    refine ⟨fun i hi ↦ ?_,fun _ hi ↦ h.step hi⟩
    unfold wide
    linarith only [(h.size hi).2,h.tiny]
  refine ⟨p,p,?_,h.start⟩
  unfold initial ramp
  push_cast
  linarith only [sq_nonneg s]

theorem patches (p : MeasuredPass κ m z (4*T) v j a B C L ε D 1 V R ρ u Z)
    (hL : L ≤ limit T) (hu : 0 ≤ u) (hε : ε ≤ 1/1000)
    (ha : Admissible a ε D) (hm : MassTest κ c m a) (reg : Regime d κ c 1)
    (h : Range T n s ε D (2*u) V) (hn : 0 < n)
    (sun : SolarData κ c) (margin : ∀ i, Adequate (margins node box i))
    (allowed : ∀ i, Allowed (box i)) (obs : AtVertices κ c node (4*T) v) :
    Patches κ c z T n (physical s) box := by
  have hp := p.chain ha hm reg hε
  have hc : SJSUShear.Caps B C T :=
    ⟨p.measured.Bmax,fun i hi ↦ (p.measured.Cmax i hi).trans hL⟩
  have clear : Clear (4*T) (fun i ↦ (j i).jet κ c) := by
    intro i hi t ht
    obtain ⟨_,hb⟩ := p.steps i hi
    exact (hb.edges.distance ha ht).apart reg.dim
  intro x ini dx k hk y hy
  have init : ‖x 0 - (v 0).center‖ ≤ 2*u := by
    rw [ini]
    linarith only [p.initial,hu]
  exact stable_inside (mesh hp hc.frame hc.inverse) h.jumps (h.plans k) hn clear hk
    (from_solution h hp hc hk.center dx init hy) sun.physical
    (sun.sufficient margin) allowed obs

end SJSUShift
end
