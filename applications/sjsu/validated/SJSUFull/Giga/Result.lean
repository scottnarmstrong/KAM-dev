/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Giga.Stability
public import SJSUFull.Replay.RestartResult
public import SJSUFull.Long.Conclusion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite Boolean question for a planar interval of up to one billion
years on either side of the epoch. Each input supplies one initial state
and frame for every 2,500-year block, including a final target. None of
the entries are trusted. A successful test must still be provided.
-/

public section
noncomputable section
namespace SJSUReplay.Giga
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital SJSUAnalysis.Canonical

variable {x y : Nat → SJSUTaylor.Tick} {n : Nat} {z : Canonical.Phase 2}

variable {plan : Plan} {C r ρ : ℝ}

theorem Fits.physical (g : Fits plan C r ρ) (h : test plan x y n = true)
    (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ ρ) :
    Method.Result (2500*n) z := by
  obtain ⟨⟨⟨hp,hn⟩,hp'⟩,hn'⟩ := test_iff.mp h
  obtain ⟨a,p⟩ := of_blocks hp hp'
  obtain ⟨b,q⟩ := of_blocks hp hn'
  have ht : 0 < years (10000*n) := by unfold years; positivity
  rw [show (2500 : ℝ)*n = years (10000*n) by norm_num [years]; ring]
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (g.stability p q (by omega) (Nat.mul_le_mul_left 10000 hn) hx))

theorem Fits.exactOrbit (g : Fits plan C r ρ) (h : test plan x y n = true) :
    Method.Result (2500*n) (fromPhysical l ν c PlanarModel.center) := by
  apply g.physical h
  rw [physical_inverse scaling,sub_self,norm_zero]
  exact g.input

theorem Fits.canonical (g : Fits plan C r ρ) (h : test plan x y n = true)
    (hz : ‖z-fromPhysical l ν c PlanarModel.center‖ ≤ ρ/139) :
    Method.Result (2500*n) z := by
  have h0 := lipschitz hz
  rw [physical_inverse scaling,mul_div_cancel₀ _ (by norm_num : (139:ℝ) ≠ 0)] at h0
  exact g.physical h h0

theorem hundredMillion (h : test hundred x y 40000 = true)
    (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ 1/10^28) :
    FourBody ν μ z (l*(-100000000)) (l*100000000) bands millionFloors := by
  have p := fitsHundred.physical h hx
  rwa [show (2500:ℝ)*(↑(40000 : Nat)) = 100000000 by norm_num] at p

theorem hundredMillionExact (h : test hundred x y 40000 = true) :
    SJSULP.Joint (fromPhysical l ν c PlanarModel.center) (l*(-100000000)) (l*100000000) := by
  apply SJSULP.joint
  apply hundredMillion h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem hundredMillionSeparated (h : test hundred x y 40000 = true)
    (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ 1/10^28) :
    SJSULP.NoCrossing z (l*100000000) :=
  SJSULP.noCrossing (hundredMillion h hx) (by rw [mul_neg]) le_rfl

theorem billionYears (h : test billion x y 400000 = true)
    (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ 1/10^31) :
    FourBody ν μ z (l*(-1000000000)) (l*1000000000) bands millionFloors := by
  have p := fitsBillion.physical h hx
  rwa [show (2500:ℝ)*(↑(400000 : Nat)) = 1000000000 by norm_num] at p

theorem billionYearsExact (h : test billion x y 400000 = true) :
    SJSULP.Joint (fromPhysical l ν c PlanarModel.center) (l*(-1000000000)) (l*1000000000) := by
  apply SJSULP.joint
  apply billionYears h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem billionYearsSeparated (h : test billion x y 400000 = true)
    (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ 1/10^31) :
    SJSULP.NoCrossing z (l*1000000000) :=
  SJSULP.noCrossing (billionYears h hx) (by rw [mul_neg]) le_rfl

end SJSUReplay.Giga
end
