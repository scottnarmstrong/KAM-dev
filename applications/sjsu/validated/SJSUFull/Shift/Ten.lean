/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Pass
public import SJSUFull.Long.Conclusion
import Mathlib.Tactic.NormNum

/-!
Applying the moving frame comparison on the interior of a ten-million-year
pass. The two directions supply the positive and negative restart times.
-/

public section
noncomputable section
namespace SJSUShift.Ten
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarRecords
open SJSURational SJSULong.Observed

theorem range : Range 10000000 4000000 (10000000:ℝ)⁻¹
    (2/10^36) (2/10^18) (2*(1/2^160)) (24/2^96) := by
  refine ⟨SJSUShear.Scale.inv (by decide),?_,by decide,by decide⟩
  constructor <;> constructor <;> norm_num

theorem one {p : Record} {ρ : ℝ} {x : State 2} {τ : Trace 2} {z : Point 2}
    (hp : SJSULong.Observed.Sufficient p ρ)
    (test : Check p z τ) (hx : ‖x - readPoint z‖ ≤ 1/2^160) :
    Patches (l^2) c x 10000000 4000000 (physical (10000000:ℝ)⁻¹) bands := by
  obtain ⟨mp,vp⟩ := measured hp test hx
  have gr := SJSURational.Ten.gravitation
  rw [SJSURational.Ten.tolerance] at gr
  exact patches mp (by norm_num [limit]) (by norm_num) (by norm_num)
    tenMillionAdmissible gr (planarRegime gr.gravity gr.exact) range (by decide)
    solar marginsFit finalAllowed (vp.nodes (by decide) solar.physical SJSULong.Observed.fits)

variable {p q : Record} {ρ : ℝ}
variable (hp : SJSULong.Observed.Sufficient p ρ) (hn : SJSULong.Observed.Sufficient q ρ)
variable (h : Test p q)
include hp hn h

theorem both : Windows (l^2) c center 10000000 4000000 (physical (10000000:ℝ)⁻¹) bands := by
  have center_stable := SJSULong.Observed.stability hp hn h (x₀ := center)
    (by rw [sub_self,norm_zero]; exact hp.positive)
  obtain ⟨τ,τ',fp,fn⟩ := h
  refine SJSUShift.windows ?_ (one hp fp SJSURational.Ten.accurate) (one hn fn ?_)
  · simpa only [Nat.cast_ofNat] using center_stable
  · rw [reverse_read,flip_dist]
    exact SJSURational.Ten.accurate

end SJSUShift.Ten
end
