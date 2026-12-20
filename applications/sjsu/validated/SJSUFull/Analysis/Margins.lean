/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Numerical conditions on the vertex bands, preliminary regions, derivative
bounds and the final bands. The same conditions are used on every step.
-/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge

structure Margins where
  outer : Band
  node : Band
  result : Band
  speed : ℝ
  perturbation : ℝ

namespace Margins
@[expose] def alphaSlope (b : Margins) := 2*b.speed*b.perturbation/39
@[expose] def axisSlope (b : Margins) := b.outer.hi^2*b.alphaSlope
@[expose] def eccSlope (b : Margins) := 2*b.outer.apo*b.speed*b.perturbation/39
end Margins

structure Adequate (b : Margins) : Prop where
  region : Allowed b.outer
  eccMax : 0 ≤ b.outer.emax
  speed : 0 ≤ b.speed
  force : 0 ≤ b.perturbation
  speedTest : 40*(1+b.outer.emax)/b.outer.peri ≤ b.speed^2
  lower : b.outer.lo < b.node.lo - b.axisSlope/4
  upper : b.node.hi + b.axisSlope/4 < b.outer.hi
  ecc : b.node.emax + b.eccSlope/4 < b.outer.emax
  finalLow : b.result.lo ≤ b.node.lo - b.axisSlope/8
  finalHigh : b.node.hi + b.axisSlope/8 ≤ b.result.hi
  finalMin : b.result.emin = 0 ∨ b.result.emin ≤ b.node.emin - b.eccSlope/8
  finalMax : b.node.emax + b.eccSlope/8 ≤ b.result.emax

@[expose] def regions (m : Fin 3 → Margins) (i : Fin 3) := (m i).outer
@[expose] def nodes (m : Fin 3 → Margins) (i : Fin 3) := (m i).node
@[expose] def results (m : Fin 3 → Margins) (i : Fin 3) := (m i).result

structure Sufficient (c : Fin 3 → ℝ) (m : Fin 3 → Margins) : Prop where
  bands : ∀ i, Adequate (m i)
  separation : ∀ i k, i ≠ k → 0 < Orbital.separation (regions m) i k
  force : ∀ i, totalPerturbation c (regions m) i ≤ (m i).perturbation

theorem Sufficient.annuli {c : Fin 3 → ℝ} {m : Fin 3 → Margins} (h : Sufficient c m) :
    Annuli (regions m) := ⟨fun i ↦ (h.bands i).region,h.separation⟩

namespace Adequate
variable {b : Margins} {d : ℕ} {γ : ℝ} {q v x y : Vec d} (h : Adequate b)
include h

theorem alphaSlope : 0 ≤ b.alphaSlope :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.speed) h.force) (by norm_num)

theorem axisSlope : 0 ≤ b.axisSlope := mul_nonneg (sq_nonneg _) h.alphaSlope

theorem eccSlope : 0 ≤ b.eccSlope := by
  have hp := h.region.high
  have := h.eccMax
  have := h.speed
  have := h.force
  unfold Margins.eccSlope Band.apo
  positivity

theorem start (h₀ : Within b.node γ q v) : Strict b.outer γ q v := by
  apply Strict.of_axis h₀.pos h.region
  · linarith only [h.lower,h.axisSlope,h₀.axis.1]
  · linarith only [h.upper,h.axisSlope,h₀.axis.2]
  · linarith only [h.ecc,h.eccSlope,h₀.ecc.2]

theorem strict (h₀ : Within b.node γ q v) (hp : 0 < alpha γ x y)
    (ha : |axis γ x y - axis γ q v| ≤ b.axisSlope * (1/4))
    (he : |Orbital.ecc γ x y - Orbital.ecc γ q v| ≤ b.eccSlope * (1/4)) :
    Strict b.outer γ x y := by
  apply Strict.of_axis hp h.region
  · linarith only [h.lower,(abs_le.mp ha).1,h₀.axis.1]
  · linarith only [h.upper,(abs_le.mp ha).2,h₀.axis.2]
  · linarith only [h.ecc,(abs_le.mp he).2,h₀.ecc.2]

theorem target (h₀ : Within b.node γ q v) (hp : 0 < alpha γ x y)
    (ha : |axis γ x y - axis γ q v| ≤ b.axisSlope * (1/8))
    (he : |Orbital.ecc γ x y - Orbital.ecc γ q v| ≤ b.eccSlope * (1/8)) :
    Within b.result γ x y := by
  refine ⟨hp,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h.finalLow,(abs_le.mp ha).1,h₀.axis.1]
  · linarith only [h.finalHigh,(abs_le.mp ha).2,h₀.axis.2]
  · rcases h.finalMin with r | r
    · rw [r]; exact ecc_nonneg _ _ _
    · linarith only [r,(abs_le.mp he).1,h₀.ecc.1]
  · linarith only [h.finalMax,(abs_le.mp he).2,h₀.ecc.2]
end Adequate

/-- Conversion at two times where the reciprocal axis is positive. -/
theorem inverse_lip {x y b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : 1/x ≤ b) (hy' : 1/y ≤ b) :
    |1/x-1/y| ≤ b^2 * |x-y| := by
  have hb := (one_div_pos.mpr hx).le.trans hx'
  rw [show 1/x - 1/y = 1/x*(1/y)*(y-x) by field_simp,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/x*(1/y)),abs_sub_comm y,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hx' hy' (one_div_pos.mpr hy).le hb) (abs_nonneg _)

end SJSUAnalysis.Orbital
end
