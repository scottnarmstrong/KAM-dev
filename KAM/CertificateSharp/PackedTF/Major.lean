/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Wiener

/-!
# Fourier-majorant models at real points (HD-RUNG2, M1; statements v4 of `HD-RUNG2.md`)

`FMaj n d q win ρ σ R`: at every real cell point `v` (`|v_j| ≤ 1`), `R(·, v)` is the absolutely
convergent Fourier series `Σ_k (a_k(v) + b_k(v)) e(k·θ)` at real angles, with a per-mode part `a`
supported on the window `win` (`‖a_k(v)‖ ≤ ρ k`) and an `ℓ¹` part `b` of `(1 + |k|₁)^q`-weighted
norm at most `σ`. Real points only: the models claim nothing at complex points (design D1).

This file: the definitions (`rθ`, `ru`, `realCell`, `WinArr`, `FMaj`) and the basic algebra
(`FMaj.congr`, `FMaj.mono`, `FMaj.add`, `FMaj.smul`, `FMaj.bound`, `FMaj.ofCoeff`).
-/

@[expose] public section

noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Fourier

variable {n d : ℕ}

/-- Real angles as a complex point (`θ = λ/2π`). -/
def rθ (t : Fin n → ℝ) : Fin n → ℂ := fun i => (t i : ℂ)

/-- Real cell variables as a complex point. -/
def ru (v : Fin d → ℝ) : Fin d → ℂ := fun j => (v j : ℂ)

/-- The real cell `|v_j| ≤ 1`. -/
def realCell (d : ℕ) : Set (Fin d → ℝ) := {v | ∀ j, |v j| ≤ 1}

/-- A window array: nonnegative and zero off the window. -/
def WinArr (win : Finset (Fin n → ℤ)) (ρ : (Fin n → ℤ) → ℝ) : Prop :=
  ∀ k, 0 ≤ ρ k ∧ (k ∉ win → ρ k = 0)

/-- **Fourier majorant at real points** (v4). -/
def FMaj (n d q : ℕ) (win : Finset (Fin n → ℤ)) (ρ : (Fin n → ℤ) → ℝ) (σ : ℝ)
    (R : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) : Prop :=
  ∃ a b : (Fin n → ℤ) → (Fin d → ℝ) → ℂ,
    (∀ v ∈ realCell d, ∀ k ∉ win, a k v = 0) ∧
    (∀ v ∈ realCell d, SummableW (polyWt q) fun k => b k v) ∧
    (∀ t : Fin n → ℝ, ∀ v ∈ realCell d,
      R (rθ t) (ru v) = fourierSum (fun k => a k v + b k v) (rθ t)) ∧
    (∀ k ∈ win, ∀ v ∈ realCell d, ‖a k v‖ ≤ ρ k) ∧
    (∀ v ∈ realCell d, wNorm (polyWt q) (fun k => b k v) ≤ σ)

/-- Characters have modulus one at real points. -/
theorem norm_character_rθ (k : Fin n → ℤ) (t : Fin n → ℝ) : ‖character k (rθ t)‖ = 1 :=
  norm_character_real k t

/-! ### Summability of the two parts -/

theorem summable_norm_of_support {win : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : ∀ k ∉ win, a k = 0) : Summable fun k => ‖a k‖ :=
  summable_of_ne_finset_zero (s := win) fun _k hk => by simp [ha _k hk]

theorem tsum_norm_le_of_support {win : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    {ρ : (Fin n → ℤ) → ℝ} (ha : ∀ k ∉ win, a k = 0) (hρ : ∀ k ∈ win, ‖a k‖ ≤ ρ k) :
    ∑' k, ‖a k‖ ≤ ∑ k ∈ win, ρ k := by
  rw [tsum_eq_sum (s := win) fun k hk => by simp [ha k hk]]
  exact Finset.sum_le_sum hρ

theorem summable_norm_add {q : ℕ} {win : Finset (Fin n → ℤ)} {a b : (Fin n → ℤ) → ℂ}
    (ha : ∀ k ∉ win, a k = 0) (hb : SummableW (polyWt q) b) :
    Summable fun k => ‖a k + b k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
    ((summable_norm_of_support ha).add (hb.norm (isWeight_polyWt q)))

/-! ### The basic algebra -/

/-- Congruence at real points. -/
theorem FMaj.congr {q : ℕ} {win : Finset (Fin n → ℤ)} {ρ : (Fin n → ℤ) → ℝ} {σ : ℝ}
    {R R' : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (h : FMaj n d q win ρ σ R)
    (hR : ∀ t : Fin n → ℝ, ∀ v ∈ realCell d, R (rθ t) (ru v) = R' (rθ t) (ru v)) :
    FMaj n d q win ρ σ R' := by
  obtain ⟨a, b, h0, h1, h2, h3, h4⟩ := h
  exact ⟨a, b, h0, h1, fun t v hv => (hR t v hv).symm.trans (h2 t v hv), h3, h4⟩

theorem polyWt_mono {q q' : ℕ} (hq : q' ≤ q) (k : Fin n → ℤ) : polyWt q' k ≤ polyWt q k :=
  pow_le_pow_right₀ (by linarith [modeSize_nonneg k]) hq

/-- Monotonicity in the majorants and the weight order. -/
theorem FMaj.mono {q q' : ℕ} {win : Finset (Fin n → ℤ)} {ρ ρ' : (Fin n → ℤ) → ℝ} {σ σ' : ℝ}
    {R : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (h : FMaj n d q win ρ σ R) (hq : q' ≤ q)
    (hρ : ∀ k ∈ win, ρ k ≤ ρ' k) (hσ : σ ≤ σ') : FMaj n d q' win ρ' σ' R := by
  obtain ⟨a, b, h0, h1, h2, h3, h4⟩ := h
  have hle : ∀ v, ∀ k, ‖b k v‖ * polyWt q' k ≤ ‖b k v‖ * polyWt q k :=
    fun v k => mul_le_mul_of_nonneg_left (polyWt_mono hq k) (norm_nonneg _)
  refine ⟨a, b, h0, fun v hv => ?_, h2, fun k hk v hv => (h3 k hk v hv).trans (hρ k hk),
    fun v hv => ?_⟩
  · exact Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _)
      ((isWeight_polyWt q').nonneg k)) (hle v) (h1 v hv)
  · refine le_trans ?_ ((h4 v hv).trans hσ)
    exact Summable.tsum_le_tsum (hle v)
      (Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _)
        ((isWeight_polyWt q').nonneg k)) (hle v) (h1 v hv)) (h1 v hv)

/-- **Sum.** -/
theorem FMaj.add {q : ℕ} {win : Finset (Fin n → ℤ)} {ρA ρB : (Fin n → ℤ) → ℝ} {σA σB : ℝ}
    {R S : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hR : FMaj n d q win ρA σA R)
    (hS : FMaj n d q win ρB σB S) :
    FMaj n d q win (fun k => ρA k + ρB k) (σA + σB) (fun θ u => R θ u + S θ u) := by
  obtain ⟨a, b, ha0, hb1, hR2, ha3, hb4⟩ := hR
  obtain ⟨a', b', ha0', hb1', hS2, ha3', hb4'⟩ := hS
  refine ⟨fun k v => a k v + a' k v, fun k v => b k v + b' k v, fun v hv k hk => ?_,
    fun v hv => ?_, fun t v hv => ?_, fun k hk v hv => ?_, fun v hv => ?_⟩
  · simp [ha0 v hv k hk, ha0' v hv k hk]
  · exact Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _)
      ((isWeight_polyWt q).nonneg k))
      (fun k => by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) ((isWeight_polyWt q).nonneg k))
      ((hb1 v hv).add (hb1' v hv))
  · show R (rθ t) (ru v) + S (rθ t) (ru v) =
      fourierSum (fun k => (a k v + a' k v) + (b k v + b' k v)) (rθ t)
    rw [hR2 t v hv, hS2 t v hv]
    unfold fourierSum
    have s1 := (summable_norm_add (ha0 v hv) (hb1 v hv))
    have s2 := (summable_norm_add (ha0' v hv) (hb1' v hv))
    have e1 : Summable fun k => (a k v + b k v) * character k (rθ t) :=
      Summable.of_norm (by simpa [norm_mul, norm_character_rθ] using s1)
    have e2 : Summable fun k => (a' k v + b' k v) * character k (rθ t) :=
      Summable.of_norm (by simpa [norm_mul, norm_character_rθ] using s2)
    rw [← e1.tsum_add e2]
    exact tsum_congr fun k => by ring
  · exact (norm_add_le _ _).trans (add_le_add (ha3 k hk v hv) (ha3' k hk v hv))
  · unfold wNorm
    have hw := (isWeight_polyWt (n := n) q).nonneg
    calc ∑' k, ‖b k v + b' k v‖ * polyWt q k
        ≤ ∑' k, (‖b k v‖ * polyWt q k + ‖b' k v‖ * polyWt q k) :=
          Summable.tsum_le_tsum (fun k => by
            rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw k))
            (Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (hw k))
              (fun k => by
                rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw k))
              ((hb1 v hv).add (hb1' v hv))) ((hb1 v hv).add (hb1' v hv))
      _ = wNorm (polyWt q) (fun k => b k v) + wNorm (polyWt q) (fun k => b' k v) :=
          (hb1 v hv).tsum_add (hb1' v hv)
      _ ≤ σA + σB := add_le_add (hb4 v hv) (hb4' v hv)

/-- **Scaling** by a complex constant. -/
theorem FMaj.smul {q : ℕ} {win : Finset (Fin n → ℤ)} {ρ : (Fin n → ℤ) → ℝ} {σ : ℝ}
    {R : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hR : FMaj n d q win ρ σ R) (c : ℂ) :
    FMaj n d q win (fun k => ‖c‖ * ρ k) (‖c‖ * σ) (fun θ u => c * R θ u) := by
  obtain ⟨a, b, ha0, hb1, hR2, ha3, hb4⟩ := hR
  refine ⟨fun k v => c * a k v, fun k v => c * b k v, fun v hv k hk => by simp [ha0 v hv k hk],
    fun v hv => ?_, fun t v hv => ?_, fun k hk v hv => ?_, fun v hv => ?_⟩
  · simpa [SummableW, norm_mul, mul_assoc] using (hb1 v hv).mul_left ‖c‖
  · show c * R (rθ t) (ru v) = fourierSum (fun k => c * a k v + c * b k v) (rθ t)
    rw [hR2 t v hv]
    unfold fourierSum
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by ring
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha3 k hk v hv) (norm_nonneg _)
  · unfold wNorm
    simp only [norm_mul, mul_assoc]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hb4 v hv) (norm_nonneg _)

/-- **The sup bound** at real points: `‖R‖ ≤ Σ_win ρ + σ`. -/
theorem FMaj.bound {q : ℕ} {win : Finset (Fin n → ℤ)} {ρ : (Fin n → ℤ) → ℝ} {σ : ℝ}
    {R : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hR : FMaj n d q win ρ σ R) (t : Fin n → ℝ)
    {v : Fin d → ℝ} (hv : v ∈ realCell d) : ‖R (rθ t) (ru v)‖ ≤ (∑ k ∈ win, ρ k) + σ := by
  obtain ⟨a, b, ha0, hb1, hR2, ha3, hb4⟩ := hR
  rw [hR2 t v hv]
  have s1 := summable_norm_add (ha0 v hv) (hb1 v hv)
  have hsa := summable_norm_of_support (ha0 v hv)
  have hsb := (hb1 v hv).norm (isWeight_polyWt q)
  unfold fourierSum
  calc ‖∑' k, (a k v + b k v) * character k (rθ t)‖
      ≤ ∑' k, ‖(a k v + b k v) * character k (rθ t)‖ :=
        norm_tsum_le_tsum_norm (by simpa [norm_mul, norm_character_rθ] using s1)
    _ = ∑' k, ‖a k v + b k v‖ := tsum_congr fun k => by
        rw [norm_mul, norm_character_rθ, mul_one]
    _ ≤ ∑' k, (‖a k v‖ + ‖b k v‖) :=
        Summable.tsum_le_tsum (fun k => norm_add_le _ _) s1 (hsa.add hsb)
    _ = (∑' k, ‖a k v‖) + ∑' k, ‖b k v‖ := hsa.tsum_add hsb
    _ ≤ (∑ k ∈ win, ρ k) + σ := by
        refine add_le_add (tsum_norm_le_of_support (ha0 v hv) (fun k hk => ha3 k hk v hv)) ?_
        refine le_trans ?_ (hb4 v hv)
        exact Summable.tsum_le_tsum (fun k => le_mul_of_one_le_right (norm_nonneg _)
          ((isWeight_polyWt q).one_le k)) hsb (hb1 v hv)

end KAM.CertificateSharp.PackedTF
