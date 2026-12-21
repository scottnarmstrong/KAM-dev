/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Directions.Width
public import SJSUFull.Directions.Volume

/-!
Enlargement for the original schedule. These implications have two
finite hypotheses, one for the trace and one for the two starting frames.
-/

public section
noncomputable section
namespace SJSUDirections
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUReplay.Method
open SJSUPacked SJSUSchedule.Million MeasureTheory

variable {n : ℕ} (ht : test n = true) (ha : aligned = true)
include ht ha

theorem overRegion {x : Phase} (hx : region x) :
    Result (2500*n) (fromPhysical l ν c x) := by
  apply fromTrace ht ha
  rw [physical_inverse scaling]
  exact hx

theorem atWitness : Result (2500*n) (fromPhysical l ν c (center + shift witness)) :=
  overRegion ht ha beyond.1

theorem volumeBound (m : Measure Phase) [m.IsAddHaarMeasure] :
    ENNReal.ofReal (111789 * 10^42) * m {x | ‖x-center‖ ≤ 1/10^21} ≤
      m {x | Result (2500*n) (fromPhysical l ν c x)} :=
  (volume_gain m).trans (measure_mono fun _ hx => overRegion ht ha hx)

end SJSUDirections
end
