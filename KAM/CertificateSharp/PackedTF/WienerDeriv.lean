/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Wiener
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Termwise angle derivatives of Fourier series at real points (HD-RUNG2, M1)

A Fourier series whose coefficients are summable against the weight `1 + |k|₁` is differentiable
along every real angle line, termwise: `d/ds Σ a_k e(k·(t + s eᵢ)) = Σ 2πi kᵢ a_k e(k·t)` at
`s = 0` (`hasDerivAt_fourierSum_line`). This is the exact angle derivative of the per-mode and
`ℓ¹` parts of a majorant model (no Cauchy estimate): with `∂/∂λᵢ = (2π)⁻¹ ∂/∂θᵢ` the coefficient
is `i kᵢ a_k`, of modulus `|kᵢ| |a_k| ≤ (1 + |k|₁) |a_k|`.
-/

@[expose] public section

noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Fourier
open scoped Real

variable {n : ℕ}

/-- The character along a real angle line: `e(k·(t + s eᵢ)) = e(k·t) · exp(2πi kᵢ s)`. -/
theorem character_line_real (k : Fin n → ℤ) (t : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    character k (fun j => ((t + Pi.single i s : Fin n → ℝ) j : ℂ)) =
      character k (fun j => (t j : ℂ)) * Complex.exp (2 * π * Complex.I * (k i : ℂ) * s) := by
  unfold character
  rw [← Complex.exp_add]
  congr 1
  have h : ∀ j, ((t + Pi.single i s : Fin n → ℝ) j : ℂ) =
      (t j : ℂ) + ((Pi.single i s : Fin n → ℝ) j : ℂ) := by
    intro j
    simp
  simp only [h, mul_add, Finset.sum_add_distrib]
  have hs : (∑ j, (k j : ℂ) * ((Pi.single i s : Fin n → ℝ) j : ℂ)) = (k i : ℂ) * s := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  ring

theorem hasDerivAt_exp_line (c : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * s)) (c * Complex.exp (c * s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c s := by
    simpa using ((hasDerivAt_id s).ofReal_comp).const_mul c
  have := h1.cexp
  simpa [mul_comm] using this

/-- **The termwise angle derivative** at real points. -/
theorem hasDerivAt_fourierSum_line {a : (Fin n → ℤ) → ℂ} (ha : SummableW (polyWt 1) a)
    (t : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s : ℝ => fourierSum a (fun j => ((t + Pi.single i s : Fin n → ℝ) j : ℂ)))
      (fourierSum (fun k => 2 * π * Complex.I * (k i : ℂ) * a k) (fun j => (t j : ℂ))) 0 := by
  set e : (Fin n → ℤ) → ℂ := fun k => character k (fun j => (t j : ℂ))
  set c : (Fin n → ℤ) → ℂ := fun k => 2 * π * Complex.I * (k i : ℂ)
  have hline : ∀ s : ℝ, fourierSum a (fun j => ((t + Pi.single i s : Fin n → ℝ) j : ℂ)) =
      ∑' k, a k * e k * Complex.exp (c k * s) := by
    intro s
    unfold fourierSum
    refine tsum_congr fun k => ?_
    rw [character_line_real]
    simp only [e, c]
    ring
  simp_rw [hline]
  have hnorm_e : ∀ k, ‖e k‖ = 1 := fun k => norm_character_real k t
  have hc : ∀ k, ‖c k‖ ≤ 2 * π * (1 + modeSize k) := by
    intro k
    have hk : |((k i : ℤ) : ℝ)| ≤ modeSize k :=
      Finset.single_le_sum (f := fun j => |((k j : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos, modeSize_nonneg k, abs_nonneg ((k i : ℤ) : ℝ)]
  have hexp : ∀ k (s : ℝ), ‖Complex.exp (c k * s)‖ = 1 := by
    intro k s
    rw [Complex.norm_exp]
    simp [c]
  have hu : Summable fun k => 2 * π * (‖a k‖ * polyWt 1 k) := ha.mul_left _
  have hder : ∀ k (s : ℝ), HasDerivAt (fun s : ℝ => a k * e k * Complex.exp (c k * s))
      (a k * e k * (c k * Complex.exp (c k * s))) s :=
    fun k s => (hasDerivAt_exp_line (c k) s).const_mul _
  have hbd : ∀ k (s : ℝ), ‖a k * e k * (c k * Complex.exp (c k * s))‖ ≤
      2 * π * (‖a k‖ * polyWt 1 k) := by
    intro k s
    rw [norm_mul, norm_mul, norm_mul, hnorm_e, hexp, mul_one, mul_one]
    unfold polyWt
    rw [pow_one]
    calc ‖a k‖ * ‖c k‖ ≤ ‖a k‖ * (2 * π * (1 + modeSize k)) :=
          mul_le_mul_of_nonneg_left (hc k) (norm_nonneg _)
      _ = 2 * π * (‖a k‖ * (1 + modeSize k)) := by ring
  have h0 : Summable fun k => a k * e k * Complex.exp (c k * (0 : ℝ)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ((ha.norm
      (isWeight_polyWt 1)))
    rw [norm_mul, norm_mul, hnorm_e, hexp, mul_one, mul_one]
  have := hasDerivAt_tsum hu hder hbd h0 0
  convert this using 1
  unfold fourierSum
  refine tsum_congr fun k => ?_
  simp only [e, c, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring
