/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Design
import Mathlib.Tactic.NormNum

/-!
Extra room for independent segment starts at the longer precision.
The smaller inverse ceiling follows from the same rounded inverse test.
No assumption is made about how the proposed starts were chosen.
-/

public section
noncomputable section
namespace SJSULong.Shooting
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel
open SJSURational

theorem inverse : InvertibleTest 11000000000 (1/2^12) (18/2^60) 11100000000 := by
  constructor <;> norm_num

theorem design :
    Parameters 4000000000 4040000000 6 11100000000 (2/10^44) (2/10^22) 1
      (2/2^140) (24/2^74) (11101/10^25) (1/10^31) (1/2^140) := by
  constructor
  · constructor <;> norm_num [delta, forcing, ell]
  · norm_num
  · norm_num

@[expose] def Uniform : Prop :=
  Pair 4000000000 11000000000 140 74 Billion.limits Billion.primary Billion.coeff Billion.epoch

theorem uniform {z : Phase 2} (h : Uniform) (hx : ‖input l μ ν z-center‖ ≤ 1/10^31) :
    PlanarBridge.FourBody ν μ z (l*(-1000000000)) (l*1000000000) Long.bands
      PlanarBridge.longFloors := by
  have hh := SJSULong.stability h (by decide) Billion.close
    (Billion.accurate.trans (by norm_num)) Billion.gravitation
    (by norm_num [Billion.limits]) (by rw [Billion.tolerance]; exact billionAdmissible)
    (by norm_num) design inverse hx
  simpa only [Result,show years 4000000000 = 1000000000 by norm_num [years]]
    using result (by decide) hh

theorem uniformExact (h : Uniform) :
    PlanarBridge.FourBody ν μ (fromPhysical l ν c center) (l*(-1000000000)) (l*1000000000)
      Long.bands PlanarBridge.longFloors := by
  apply uniform h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

end SJSULong.Shooting
end
