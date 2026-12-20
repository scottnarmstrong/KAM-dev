/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalLong
public import SJSUFull.Bridge.PlanarTransfer
import Mathlib.Tactic.NormNum

/-! Conditional forward trajectory results in KAM-dev coordinates. -/
public section
noncomputable section
namespace SJSUAnalysis.PlanarBridge
open SJSURational Canonical PlanarModel

theorem tenMillion (h : Ten.Test) {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^25) :
    ProjectResult ν μ z 0 (l*10000000) Long.bands := by
  simpa only [mul_zero] using transfer scaling (by norm_num) (by norm_num) (Ten.stability h hx)

theorem tenMillionExact (h : Ten.Test) :
    ProjectResult ν μ (fromPhysical l ν c center) 0 (l*10000000) Long.bands := by
  apply tenMillion h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem billion (h : Billion.Test) {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^31) :
    ProjectResult ν μ z 0 (l*1000000000) Long.bands := by
  simpa only [mul_zero] using transfer scaling (by norm_num) (by norm_num) (Billion.stability h hx)

theorem billionExact (h : Billion.Test) :
    ProjectResult ν μ (fromPhysical l ν c center) 0 (l*1000000000) Long.bands := by
  apply billion h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

end SJSUAnalysis.PlanarBridge
end
