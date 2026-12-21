/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Stability
public import SJSUFull.Replay.RestartResult
public import SJSUFull.Long.Conclusion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite Boolean question for a planar interval of up to ten million
years on either side of the epoch. Each input supplies one initial state
and frame for every 2,500-year block, including a final target. None of
the entries are trusted. A successful test must still be provided.
-/

public section
noncomputable section
namespace SJSUReplay.Ten
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital SJSUAnalysis.Canonical

variable {x y : Nat → SJSUTaylor.Tick} {n : Nat} {z : Canonical.Phase 2}

theorem physical (h : test x y n = true)
    (hx : ‖input l μ ν z-PlanarModel.center‖ ≤ 1/10^25) :
    Method.Result (2500*n) z := by
  obtain ⟨⟨⟨hp,hn⟩,hp'⟩,hn'⟩ := test_iff.mp h
  obtain ⟨a,p⟩ := of_blocks hp hp'
  obtain ⟨b,q⟩ := of_blocks hp hn'
  have ht : 0 < years (10000*n) := by unfold years; positivity
  rw [show (2500 : ℝ)*n = years (10000*n) by norm_num [years]; ring]
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (stability p q (by omega) (by unfold ticks; omega) hx))

theorem exactOrbit (h : test x y n = true) :
    Method.Result (2500*n) (fromPhysical l ν c PlanarModel.center) := by
  apply physical h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem canonical (h : test x y n = true)
    (hz : ‖z-fromPhysical l ν c PlanarModel.center‖ ≤ (1/10^25)/139) :
    Method.Result (2500*n) z := by
  have h0 := lipschitz hz
  rw [physical_inverse scaling,mul_div_cancel₀ _ (by norm_num : (139:ℝ) ≠ 0)] at h0
  exact physical h h0

theorem tenMillion (h : test x y 4000 = true)
    (hx : ‖input l μ ν z-PlanarModel.center‖ ≤ 1/10^25) :
    FourBody ν μ z (l*(-10000000)) (l*10000000) bands millionFloors := by
  have p := physical h hx
  rwa [show (2500:ℝ)*(↑(4000 : Nat)) = 10000000 by norm_num] at p

theorem exactInput (h : test x y 4000 = true) :
    SJSULP.Joint (fromPhysical l ν c PlanarModel.center) (l*(-10000000)) (l*10000000) := by
  apply SJSULP.joint
  apply tenMillion h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem noCrossing (h : test x y 4000 = true)
    (hx : ‖input l μ ν z-PlanarModel.center‖ ≤ 1/10^25) :
    SJSULP.NoCrossing z (l*10000000) :=
  SJSULP.noCrossing (tenMillion h hx) (by rw [mul_neg]) le_rfl

end SJSUReplay.Ten
end
