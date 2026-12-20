/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalTargets
import Mathlib.Tactic.NormNum

/-! Conditional implications of the longer uniform tests. No execution
of the rational tests is asserted by these theorems. -/
public section
noncomputable section
namespace SJSURational
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel

namespace Ten

@[expose] def Test : Prop :=
  ∃ τ : Trace 2, UniformTests Long.windows 40000000 110000000 (1/2^160) (1/2^96)
    limits primary coeff epoch τ

theorem stability (test : Test) {x₀ : State 2} (hx : ‖x₀-center‖ ≤ 1/10^25) :
    Stable (l^2) c x₀ 0 10000000 Long.bands := by
  obtain ⟨τ,h⟩ := test
  have hp := h.evidence close (x := center) (by simpa using accurate) (by norm_num) (by norm_num)
  have gr := gravitation
  have readings := h.readings close gr (by norm_num [limits])
  rw [tolerance] at gr hp
  have hc := tenMillionDesign
  rw [show (2:ℝ)/2^160 = 2*(1/2^160) by norm_num] at hc
  have hpass : Pass (l^2) (ratios coeff) center 40000000 (seen τ) (paths τ)
      tenMillionTolerance 110000000 (18/2^60) (24/2^96) (1/2^160) := by
    norm_num [frameUnit] at hp ⊢
    exact hp
  have inv : InvertibleTest 110000000 (1/2^12) (18/2^60) 120000000 := by
    constructor <;> norm_num
  have hf : ForwardEnclosed (l^2) c x₀ (years 40000000) 40000000 (seen τ) :=
    hc.forward (by decide) gr tenMillionAdmissible (planarRegime gr.gravity gr.exact)
      inv (by norm_num) hpass hx
  rw [show (10000000:ℝ) = years 40000000 by norm_num [years]]
  exact Long.stable hf (by decide) solar readings

end Ten

namespace Billion

@[expose] def Test : Prop :=
  ∃ τ : Trace 2, UniformTests Long.windows 4000000000 11000000000 (1/2^224) (1/2^104)
    limits primary coeff epoch τ

theorem stability (test : Test) {x₀ : State 2} (hx : ‖x₀-center‖ ≤ 1/10^31) :
    Stable (l^2) c x₀ 0 1000000000 Long.bands := by
  obtain ⟨τ,h⟩ := test
  have hp := h.evidence close (x := center) (by simpa using accurate) (by norm_num) (by norm_num)
  have gr := gravitation
  have readings := h.readings close gr (by norm_num [limits])
  rw [tolerance] at gr hp
  have hc := billionDesign
  rw [show (2:ℝ)/2^224 = 2*(1/2^224) by norm_num] at hc
  have hpass : Pass (l^2) (ratios coeff) center 4000000000 (seen τ) (paths τ)
      billionTolerance 11000000000 (18/2^60) (24/2^104) (1/2^224) := by
    norm_num [frameUnit] at hp ⊢
    exact hp
  have inv : InvertibleTest 11000000000 (1/2^12) (18/2^60) 12000000000 := by
    constructor <;> norm_num
  have hf : ForwardEnclosed (l^2) c x₀ (years 4000000000) 4000000000 (seen τ) :=
    hc.forward (by decide) gr billionAdmissible (planarRegime gr.gravity gr.exact)
      inv (by norm_num) hpass hx
  rw [show (1000000000:ℝ) = years 4000000000 by norm_num [years]]
  exact Long.stable hf (by decide) solar readings

end Billion

end SJSURational
end
