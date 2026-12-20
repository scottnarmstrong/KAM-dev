/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Bridge.SpatialTransfer
public import SJSUFull.Analysis.SpatialBands
public import SJSUFull.Analysis.SpatialData
import Mathlib.Tactic.NormNum

/-!
Project-level theorem for the spatial vector model. Every remaining premise
describes numerical records at the epoch, on the steps or at their endpoints.
-/
public section
noncomputable section
namespace SJSUAnalysis.SpatialBridge
open Canonical Orbital SpatialSummary SpatialModel SpatialRecords

/-- After reversing velocity in the backward trace, both passes use
a nonnegative time argument. No true trajectory is assumed. -/
@[expose] def Computation : Prop :=
  ∃ (v v' : ℕ → Vertex (Configuration 3)),
    (v 0).center = stored ∧ (v' 0).center = flip stored ∧
    Evidence forwardRows forwardSummary (l^2) m (v 0).center v ∧
    Evidence backwardRows backwardSummary (l^2) m (v' 0).center v' ∧
    VertexReadings (l^2) c readings 4000000 v ∧
    VertexReadings (l^2) c readings 4000000 v'

@[expose] def Million (z : Phase 3) :=
  ProjectResult ν μ z (l*(-1000000)) (l*1000000) bands

theorem stability (pass : Computation) {z : Phase 3}
    (hx : ‖input l μ ν z-center‖ ≤ 5/10^22) : Million z := by
  obtain ⟨v,v',h0,h0',⟨j,B,C,hp⟩,⟨j',B',C',hn⟩,vp,vn⟩ := pass
  have ep : Evidence forwardRows forwardSummary (l^2) m center v :=
    ⟨j,B,C,{ hp with initial := by rw [h0]; exact initial }⟩
  have en : Evidence backwardRows backwardSummary (l^2) m (flip center) v' :=
    ⟨j',B',C',{ hn with initial := by rw [h0',flip_dist]; exact initial }⟩
  exact transfer scaling (by norm_num) (by norm_num)
    (SpatialRecords.stability solar masses ep en vp vn hx)

theorem exactInput (pass : Computation) :
    Million (fromPhysical l ν c center) := by
  apply stability pass
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

end SJSUAnalysis.SpatialBridge
end
