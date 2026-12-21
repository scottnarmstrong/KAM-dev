/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Records
public import SJSUFull.Analysis.Input
import Mathlib.Tactic.NormNum

/-!
Physical and canonical conclusions with the stronger observation test.
The center for the canonical box is the exact preimage of the printed
initial state. An independently rounded anchor requires a separate bound.
-/

public section
noncomputable section
namespace SJSULong.Observed
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel
open SJSURational SJSUAnalysis.PlanarRecords

variable {p q : Record} {ρ : ℝ} (hp : Sufficient p ρ) (hn : Sufficient q ρ)
variable (h : Test p q)
include hp hn h

theorem stability {x₀ : State 2} (hx : ‖x₀-center‖ ≤ ρ) :
    Stable (l^2) c x₀ (-10000000) 10000000 bands := by
  obtain ⟨τ,τ',fp,fn⟩ := h
  obtain ⟨mp,vp⟩ := measured hp fp Ten.accurate
  obtain ⟨mn,vn⟩ := measured hn (x := flip center) fn (by
    rw [reverse_read,flip_dist]
    exact Ten.accurate)
  have gr := Ten.gravitation
  rw [Ten.tolerance] at gr
  have enc := MeasuredPass.both mp mn (by decide) tenMillionAdmissible gr
    (planarRegime gr.gravity gr.exact) (by norm_num) hx
  rw [show (10000000:ℝ) = years 40000000 by norm_num [years]]
  exact passes (by decide) enc vp vn

theorem physical {z : Phase 2} (hx : ‖input l μ ν z-center‖ ≤ ρ) :
    PlanarBridge.FourBody ν μ z (l*(-10000000)) (l*10000000) bands millionFloors :=
  PlanarBridge.reconstruct scaling planarClearances
    (PlanarBridge.transfer scaling (by norm_num) (by norm_num) (stability hp hn h hx))

theorem exactInput :
    SJSULP.Joint (fromPhysical l ν c center) (l*(-10000000)) (l*10000000) := by
  apply SJSULP.joint
  apply physical hp hn h
  rw [physical_inverse scaling,sub_self,norm_zero]
  exact hp.positive

theorem canonical {z : Phase 2} (hz : ‖z-fromPhysical l ν c center‖ ≤ ρ/139) :
    SJSULP.Joint z (l*(-10000000)) (l*10000000) := by
  have h0 := lipschitz hz
  rw [physical_inverse scaling,mul_div_cancel₀ _ (by norm_num : (139:ℝ) ≠ 0)] at h0
  exact SJSULP.joint (physical hp hn h h0)

theorem noCrossing {z : Phase 2} (hx : ‖input l μ ν z-center‖ ≤ ρ) :
    SJSULP.NoCrossing z (l*10000000) :=
  SJSULP.noCrossing (physical hp hn h hx) (by rw [mul_neg]) le_rfl

end SJSULong.Observed
end
