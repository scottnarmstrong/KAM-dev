/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform cost of each forward or reverse step, including its endpoint difference. -/

public section
noncomputable section
namespace SJSUShift.Range
open SJSUAnalysis
variable {T n i : ℕ} {s ε D U V : ℝ} (h : Range T n s ε D U V)
include h

theorem displacement (hi : i ≤ n) :
    ell wide ε (ramp s i) ∈ Set.Icc 0 (321*s^2/10000) := by
  obtain ⟨hl,hu⟩ := h.size hi
  unfold ell wide
  constructor
  · linarith only [hl,h.precision.state.1]
  · linarith only [hu,h.precision.state.2,h.scale.pow.1,sq_nonneg s]

theorem charge (hi : i ≤ n) :
    4*forcing wide ε D 1 (ramp s i)/15 + U + V*ramp s i ≤ 28*s^4/10^5 := by
  obtain ⟨hl,hu⟩ := h.size hi
  obtain ⟨he,hf⟩ := h.displacement hi
  have hh := pow_le_pow_left₀ he hf 2
  have hd := mul_le_mul h.precision.linear.2 hu hl (by positivity)
  have hv := mul_le_mul h.precision.frames.2 hu hl (by positivity)
  unfold forcing
  linarith only [hh,hd,hv,h.precision.positions.2,h.precision.state.2,
    show 0 ≤ s^4 by positivity]

theorem step (hi : i < n) :
    ramp s i + delta wide (factor (limit T)) ε D 1 U V (ramp s i) ≤ ramp s (i+1) := by
  have hh := mul_le_mul_of_nonneg_left (h.charge hi.le)
    (show 0 ≤ limit T by unfold limit; positivity)
  have hu := congrArg (fun x : ℝ ↦ x*s^3) h.limit_mul
  have hs := h.scale.pos
  have eq : ramp s (i+1) = ramp s i + 35*s^3/10^4 := by
    unfold ramp
    push_cast
    ring
  rw [eq]
  unfold delta factor
  linarith only [hh,hu,show 0 ≤ s^3 by positivity]

end SJSUShift.Range
end
