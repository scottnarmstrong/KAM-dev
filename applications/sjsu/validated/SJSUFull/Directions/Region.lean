/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Directions.Data
public import SJSUFull.Directions.Orbit
public import SJSUFull.Schedule.Confinement
import Mathlib.Tactic.NormNum

/-!
A two-sided enlargement of the initial region. The same conditions on
the epoch suffice for every prefix of the measured schedule.
-/

public section
namespace SJSUDirections
open SJSUTaylor SJSUSchedule SJSUSchedule.Million
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUReplay.Method SJSUPacked

/-- Two preimage tests against the actual first records of the schedule. -/
@[expose] def aligned : Bool :=
  check false (matrix coefficients) (matrix (checkpoint forwardData 0).f) (matrix positive) &&
  check true (matrix coefficients) (matrix (checkpoint backwardData 0).f) (matrix negative)

noncomputable section

@[expose] def shift := readMap (matrix coefficients) 100

/-- A union of physical cubes centered at correlated displacements. -/
@[expose] def region (x : Phase) : Prop :=
  ∃ u : Phase, ‖u‖ ≤ 1 ∧ ‖x - center - shift u‖ ≤ margin u

theorem cube {x : Phase} (h : ‖x-center‖ ≤ 1/10^21) : region x := by
  refine ⟨0,by simp,?_⟩
  simpa only [map_zero,sub_zero,margin,norm_zero,mul_zero] using h

theorem thick {x u : Phase} (hu : ‖u‖ ≤ 1)
    (hx : ‖x - center - shift u‖ ≤ 1/10^22) : region x :=
  ⟨u,hu,hx.trans (margin_min hu)⟩

theorem parallelotope {u : Phase} (hu : ‖u‖ ≤ 1) : region (center + shift u) := by
  apply thick hu
  rw [add_sub_cancel_left,sub_self,norm_zero]
  norm_num

theorem fromTrace {n : ℕ} (ht : test n = true) (ha : aligned = true)
    {z : Canonical.Phase 2} (hx : region (Canonical.input l μ ν z)) :
    Result (2500*n) z := by
  obtain ⟨u,_,hu⟩ := hx
  obtain ⟨f,g⟩ := Bool.and_eq_true _ _ |>.mp ha
  exact physical (plan := measured) (x := forwardData) (y := backwardData) ht f g hu

end
end SJSUDirections
