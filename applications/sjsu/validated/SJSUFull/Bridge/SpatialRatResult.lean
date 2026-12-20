/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalSpatial
public import SJSUFull.Bridge.SpatialResult
import Mathlib.Tactic.NormNum

/-! A rational numerical premise for the two-sided spatial theorem. -/
public section
noncomputable section
namespace SJSUAnalysis.SpatialBridge
open Canonical SpatialModel

theorem rationalMillion (test : SJSURational.Spatial.Test) {z : Phase 3}
    (hx : ‖input l μ ν z-center‖ ≤ 5/10^22) : Million z :=
  transfer scaling (by norm_num) (by norm_num) (SJSURational.Spatial.stability test hx)

theorem rationalMillionExact (test : SJSURational.Spatial.Test) :
    Million (fromPhysical l ν c center) := by
  apply rationalMillion test
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

end SJSUAnalysis.SpatialBridge
end
