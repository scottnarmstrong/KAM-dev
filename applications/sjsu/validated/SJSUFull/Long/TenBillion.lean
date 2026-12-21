/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Match
public import SJSUFull.Long.Majorants
import Mathlib.Tactic.NormNum

/-!
Ten billion years. Reuse the local rational inequalities and the masses
of the 224/104-bit comparison. Retaining more of the precision of the
two defect estimates matters at this duration. The inverse ceiling and
the forty billion quarter-year tests in each direction remain premises.
-/

public section
noncomputable section
namespace SJSULong.TenBillion
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel
open SJSUAnalysis.Canonical SJSURational

theorem admissible : Admissible (realLimits Billion.limits) (522/10^48) (767/10^25) := by
  rw [Billion.tolerance]
  constructor <;> norm_num [billionTolerance,Tolerances.stateError,Tolerances.frameError,
    Tolerances.radial,Tolerances.variation,Radial.estimate]

theorem inverse : InvertibleTest 110000000000 (1/2^12) (18/2^60) 111000000000 := by
  constructor <;> norm_num

theorem design :
    Parameters 40000000000 40400000000 6 111000000000 (522/10^48) (767/10^25) 1
      (2/2^164) (24/2^89) (11101/10^27) (1/10^34) (1/2^164) := by
  constructor
  · constructor <;> norm_num [delta,forcing,ell]
  · norm_num
  · norm_num

theorem margin :
    40400000000 * delta 6 111000000000 (522/10^48) (767/10^25) 1
      (2/2^164) (24/2^89) (11101/10^27) ≤ (997763/10^6) * (11101/10^27) := by
  norm_num [delta,forcing,ell]

@[expose] def Uniform : Prop :=
  Pair 40000000000 110000000000 164 89 Billion.limits Billion.primary Billion.coeff Billion.epoch

theorem uniform {z : Phase 2} (h : Uniform) (hx : ‖input l μ ν z-center‖ ≤ 1/10^34) :
    PlanarBridge.FourBody ν μ z (l*(-10000000000)) (l*10000000000) Long.bands
      PlanarBridge.longFloors := by
  have hh := SJSULong.stability h (by decide) Billion.close
    (Billion.accurate.trans (by norm_num)) Billion.gravitation
    (by norm_num [Billion.limits]) admissible (by norm_num) design inverse hx
  simpa only [Result,show years 40000000000 = 10000000000 by norm_num [years]]
    using result (by decide) hh

theorem uniformExact (h : Uniform) :
    PlanarBridge.FourBody ν μ (fromPhysical l ν c center) (l*(-10000000000)) (l*10000000000)
      Long.bands PlanarBridge.longFloors := by
  apply uniform h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

end SJSULong.TenBillion
end
