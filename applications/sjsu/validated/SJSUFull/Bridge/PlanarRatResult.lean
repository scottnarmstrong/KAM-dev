/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalPlanar
public import SJSUFull.Bridge.PlanarResult
import Mathlib.Tactic.NormNum

/-! A rational numerical premise for the two-sided planar theorem. -/
public section
noncomputable section
namespace SJSUAnalysis.PlanarBridge
open Canonical PlanarModel

theorem rationalMillion (test : SJSURational.Planar.Test) {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^21) : Million z :=
  transfer scaling (by norm_num) (by norm_num) (SJSURational.Planar.stability test hx)

theorem rationalMillionExact (test : SJSURational.Planar.Test) :
    Million (fromPhysical l ν c center) := by
  apply rationalMillion test
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem rationalMillionBox (test : SJSURational.Planar.Test) {z : Phase 2}
    (hx : ‖z-anchor‖ ≤ 7/10^24) : Million z :=
  rationalMillion test (canonical_box hx)

end SJSUAnalysis.PlanarBridge
end
