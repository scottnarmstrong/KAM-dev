/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Fourier.Convolution
public import KAM.Strip.FourierSeries
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Wiener algebra with a submultiplicative weight (HD-RUNG2, M1)

`KAM.Fourier.Convolution` proves the convolution estimates for the exponential weights
`e^{s|k|}`. The majorant models of HD-RUNG2 (`FMaj`) use the polynomial weights `(1 + |k|₁)^q`:
`q` angle derivatives of an `ℓ¹` part cost no Cauchy factor. This module proves the same
estimates for any weight `w ≥ 1` with `w k ≤ w l · w (k − l)` (`IsWeight`), the polynomial weight
as an instance (`isWeight_polyWt`), and the product of two absolutely summable Fourier series at
real points as the series of the convolution (`fourierSum_mul_real`).
-/

@[expose] public section

noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Fourier

variable {n : ℕ}

/-- A Fourier weight: at least one and submultiplicative. -/
structure IsWeight (w : (Fin n → ℤ) → ℝ) : Prop where
  one_le : ∀ k, 1 ≤ w k
  sub : ∀ k l, w k ≤ w l * w (k - l)

/-- Weighted absolute summability. -/
def SummableW (w : (Fin n → ℤ) → ℝ) (a : (Fin n → ℤ) → ℂ) : Prop :=
  Summable fun k => ‖a k‖ * w k

/-- The weighted `ℓ¹` norm. -/
def wNorm (w : (Fin n → ℤ) → ℝ) (a : (Fin n → ℤ) → ℂ) : ℝ := ∑' k, ‖a k‖ * w k

/-- The polynomial weight `(1 + |k|₁)^q`. -/
def polyWt (q : ℕ) (k : Fin n → ℤ) : ℝ := (1 + modeSize k) ^ q

theorem isWeight_polyWt (q : ℕ) : IsWeight (polyWt (n := n) q) where
  one_le k := one_le_pow₀ (by linarith [modeSize_nonneg k])
  sub k l := by
    unfold polyWt
    rw [← mul_pow]
    have hl := modeSize_nonneg l
    have hkl := modeSize_nonneg (k - l)
    have h := modeSize_le_add_sub k l
    exact pow_le_pow_left₀ (by linarith [modeSize_nonneg k]) (by nlinarith) q

theorem IsWeight.pos {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w) (k : Fin n → ℤ) : 0 < w k :=
  lt_of_lt_of_le one_pos (hw.one_le k)

theorem IsWeight.nonneg {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w) (k : Fin n → ℤ) : 0 ≤ w k :=
  (hw.pos k).le

/-- A weighted summable family is absolutely summable. -/
theorem SummableW.norm {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w) {a : (Fin n → ℤ) → ℂ}
    (ha : SummableW w a) : Summable fun k => ‖a k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => le_mul_of_one_le_right (norm_nonneg _) (hw.one_le k)) ha

theorem convolution_term_wt_le {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w)
    (a b : (Fin n → ℤ) → ℂ) (k l : Fin n → ℤ) :
    ‖a l * b (k - l)‖ * w k ≤ (‖a l‖ * w l) * (‖b (k - l)‖ * w (k - l)) := by
  rw [norm_mul]
  calc (‖a l‖ * ‖b (k - l)‖) * w k ≤ (‖a l‖ * ‖b (k - l)‖) * (w l * w (k - l)) :=
        mul_le_mul_of_nonneg_left (hw.sub k l) (by positivity)
    _ = (‖a l‖ * w l) * (‖b (k - l)‖ * w (k - l)) := by ring

/-- Change from output mode and summation index to the two input modes. -/
def convEquiv : ((Fin n → ℤ) × (Fin n → ℤ)) ≃ ((Fin n → ℤ) × (Fin n → ℤ)) where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by ext j <;> simp
  right_inv p := by ext j <;> simp

theorem summable_product_wt {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w) {a b : (Fin n → ℤ) → ℂ}
    (ha : SummableW w a) (hb : SummableW w b) :
    Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) => (‖a p.1‖ * w p.1) * (‖b p.2‖ * w p.2)) :=
  ha.mul_of_nonneg hb (fun k => mul_nonneg (norm_nonneg _) (hw.nonneg k))
    (fun k => mul_nonneg (norm_nonneg _) (hw.nonneg k))

theorem summable_convolution_wt {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w)
    {a b : (Fin n → ℤ) → ℂ} (ha : SummableW w a) (hb : SummableW w b) :
    Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      (‖a p.2‖ * w p.2) * (‖b (p.1 - p.2)‖ * w (p.1 - p.2))) :=
  (convEquiv (n := n)).summable_iff.mpr (summable_product_wt hw ha hb)

/-- Every convolution coefficient is absolutely convergent. -/
theorem summable_norm_convolution_wt {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w)
    {a b : (Fin n → ℤ) → ℂ} (ha : SummableW w a) (hb : SummableW w b) (k : Fin n → ℤ) :
    Summable (fun l => ‖a l * b (k - l)‖) := by
  have h := Summable.of_nonneg_of_le (fun _ => by positivity [hw.nonneg k])
    (convolution_term_wt_le hw a b k) ((summable_convolution_wt hw ha hb).prod_factor k)
  exact (summable_mul_right_iff (hw.pos k).ne').mp h

theorem convolution_wt_le {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w) {a b : (Fin n → ℤ) → ℂ}
    (ha : SummableW w a) (hb : SummableW w b) (k : Fin n → ℤ) :
    ‖convolution a b k‖ * w k ≤ ∑' l, (‖a l‖ * w l) * (‖b (k - l)‖ * w (k - l)) := by
  have hr := summable_norm_convolution_wt hw ha hb k
  calc ‖convolution a b k‖ * w k ≤ (∑' l, ‖a l * b (k - l)‖) * w k :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hr) (hw.nonneg k)
    _ = ∑' l, ‖a l * b (k - l)‖ * w k := tsum_mul_right.symm
    _ ≤ ∑' l, (‖a l‖ * w l) * (‖b (k - l)‖ * w (k - l)) :=
        Summable.tsum_le_tsum (convolution_term_wt_le hw a b k) (hr.mul_right _)
          ((summable_convolution_wt hw ha hb).prod_factor k)

/-- Multiplication preserves weighted absolute summability. -/
theorem SummableW.convolution {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w) {a b : (Fin n → ℤ) → ℂ}
    (ha : SummableW w a) (hb : SummableW w b) : SummableW w (convolution a b) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (hw.nonneg k))
    (convolution_wt_le hw ha hb) (summable_convolution_wt hw ha hb).prod

/-- The weighted norm is submultiplicative under convolution. -/
theorem wNorm_convolution_le {w : (Fin n → ℤ) → ℝ} (hw : IsWeight w) {a b : (Fin n → ℤ) → ℂ}
    (ha : SummableW w a) (hb : SummableW w b) :
    wNorm w (convolution a b) ≤ wNorm w a * wNorm w b := by
  have hm := summable_convolution_wt hw ha hb
  calc wNorm w (convolution a b) ≤
        ∑' k, ∑' l, (‖a l‖ * w l) * (‖b (k - l)‖ * w (k - l)) :=
        Summable.tsum_le_tsum (convolution_wt_le hw ha hb) (ha.convolution hw hb) hm.prod
    _ = ∑' p : (Fin n → ℤ) × (Fin n → ℤ), (‖a p.2‖ * w p.2) * (‖b (p.1 - p.2)‖ * w (p.1 - p.2)) :=
        hm.tsum_prod.symm
    _ = ∑' p : (Fin n → ℤ) × (Fin n → ℤ), (‖a p.1‖ * w p.1) * (‖b p.2‖ * w p.2) :=
        (convEquiv (n := n)).tsum_eq (fun p => (‖a p.1‖ * w p.1) * (‖b p.2‖ * w p.2))
    _ = wNorm w a * wNorm w b :=
        (ha.tsum_mul_tsum hb (summable_product_wt hw ha hb)).symm

/-! ### The product of Fourier series at real points -/

/-- At real points the terms of an absolutely summable Fourier series are absolutely summable. -/
theorem summable_coeff_mul_character_real {a : (Fin n → ℤ) → ℂ}
    (ha : Summable fun k => ‖a k‖) (t : Fin n → ℝ) :
    Summable fun k => ‖a k * character k (fun j => (t j : ℂ))‖ := by
  simpa [norm_mul, norm_character_real] using ha

/-- **The product of two absolutely summable Fourier series**, at real points, is the series of
the convolution of their coefficients. -/
theorem fourierSum_mul_real {a b : (Fin n → ℤ) → ℂ} (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) (t : Fin n → ℝ) :
    fourierSum a (fun j => (t j : ℂ)) * fourierSum b (fun j => (t j : ℂ)) =
      fourierSum (convolution a b) (fun j => (t j : ℂ)) := by
  set θ : Fin n → ℂ := fun j => (t j : ℂ)
  have hA := summable_coeff_mul_character_real ha t
  have hB := summable_coeff_mul_character_real hb t
  -- the double series over the two input modes
  have hpair : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      ‖a p.1 * character p.1 θ * (b p.2 * character p.2 θ)‖ :=
    (hA.mul_of_nonneg hB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun p => (norm_mul _ _).symm
  have h1 : fourierSum a θ * fourierSum b θ =
      ∑' p : (Fin n → ℤ) × (Fin n → ℤ), a p.1 * character p.1 θ * (b p.2 * character p.2 θ) :=
    tsum_mul_tsum_of_summable_norm hA hB
  -- reindex by the output mode
  set g : (Fin n → ℤ) × (Fin n → ℤ) → ℂ := fun p => a p.2 * b (p.1 - p.2) * character p.1 θ
  have hge : ∀ p, g (convEquiv.symm p) = a p.1 * character p.1 θ * (b p.2 * character p.2 θ) := by
    intro p
    simp only [g, convEquiv, Equiv.coe_fn_symm_mk, add_sub_cancel_left]
    rw [← character_mul]
    ring
  have h2 : (∑' p : (Fin n → ℤ) × (Fin n → ℤ), a p.1 * character p.1 θ * (b p.2 * character p.2 θ))
      = ∑' p, g p := by
    rw [← (convEquiv (n := n)).symm.tsum_eq g]
    exact tsum_congr fun p => (hge p).symm
  have hgs : Summable fun p => ‖g p‖ := by
    have : (fun p => ‖g p‖) =
        (fun p => ‖a p.1 * character p.1 θ * (b p.2 * character p.2 θ)‖) ∘ convEquiv := by
      funext p
      have := hge (convEquiv p)
      simp only [Equiv.symm_apply_apply] at this
      simp [Function.comp, this]
    rw [this]
    exact (convEquiv (n := n)).summable_iff.mpr hpair
  have h3 : (∑' p, g p) = ∑' k, ∑' l, g (k, l) := hgs.of_norm.tsum_prod
  rw [h1, h2, h3]
  unfold fourierSum convolution
  refine tsum_congr fun k => ?_
  simp only [g]
  rw [← tsum_mul_right]
