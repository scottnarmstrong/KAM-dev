/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Uniform
import Mathlib.Tactic.NormNum

/-!
Two-sided statements for the longer test designs, without requiring
a particular list of measured bounds. No global trajectory data are
asserted for the billion-year design.
-/

public section
noncomputable section
namespace SJSULong
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel
open SJSURational

@[expose] def TenTest : Prop :=
  Pair 40000000 110000000 160 96 Ten.limits Ten.primary Ten.coeff Ten.epoch

@[expose] def BillionTest : Prop :=
  Pair 4000000000 11000000000 224 104 Billion.limits Billion.primary Billion.coeff Billion.epoch

theorem ten {z : Phase 2} (h : TenTest) (hx : ‖input l μ ν z-center‖ ≤ 1/10^25) :
    PlanarBridge.FourBody ν μ z (l*(-10000000)) (l*10000000) Long.bands
      PlanarBridge.longFloors := by
  have inv : InvertibleTest 110000000 (1/2^12) (18/2^60) 120000000 := by
    constructor <;> norm_num
  have hh := stability h (by decide) Ten.close Ten.accurate Ten.gravitation
    (by norm_num [Ten.limits]) (by rw [Ten.tolerance]; exact tenMillionAdmissible)
    (by norm_num) tenMillionDesign inv hx
  simpa only [Result,show years 40000000 = 10000000 by norm_num [years]]
    using result (by decide) hh

theorem billion {z : Phase 2} (h : BillionTest) (hx : ‖input l μ ν z-center‖ ≤ 1/10^31) :
    PlanarBridge.FourBody ν μ z (l*(-1000000000)) (l*1000000000) Long.bands
      PlanarBridge.longFloors := by
  have inv : InvertibleTest 11000000000 (1/2^12) (18/2^60) 12000000000 := by
    constructor <;> norm_num
  have hh := stability h (by decide) Billion.close Billion.accurate Billion.gravitation
    (by norm_num [Billion.limits]) (by rw [Billion.tolerance]; exact billionAdmissible)
    (by norm_num) billionDesign inv hx
  simpa only [Result,show years 4000000000 = 1000000000 by norm_num [years]]
    using result (by decide) hh

theorem tenExact (h : TenTest) :
    PlanarBridge.FourBody ν μ (fromPhysical l ν c center) (l*(-10000000)) (l*10000000)
      Long.bands PlanarBridge.longFloors := by
  apply ten h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem billionExact (h : BillionTest) :
    PlanarBridge.FourBody ν μ (fromPhysical l ν c center) (l*(-1000000000)) (l*1000000000)
      Long.bands PlanarBridge.longFloors := by
  apply billion h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

end SJSULong
end
