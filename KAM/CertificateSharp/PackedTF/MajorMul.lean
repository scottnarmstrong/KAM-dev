/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Major

/-!
# The product of Fourier-majorant models (HD-RUNG2, M1)

`FMaj.mul`: the product of two `FMaj` remainders. The per-mode parts convolve per mode
(`mconv win₁ ρ₁ ρ₂` on the output window); everything else (the per-mode convolution off the
output window, and every term with an `ℓ¹` factor) is an `ℓ¹` part, bounded through the
submultiplicative weight: `Σ_{k ∈ Big ∖ win₃} wt(k) mconv(k) + ‖ρ₁‖_w σ₂ + σ₁ ‖ρ₂‖_w + σ₁ σ₂`.
-/

@[expose] public section

noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Fourier

variable {n d : ℕ}

/-- Convolution of arrays over the support `S` of the first argument. -/
def mconv (S : Finset (Fin n → ℤ)) (a b : (Fin n → ℤ) → ℝ) (k : Fin n → ℤ) : ℝ :=
  ∑ l ∈ S, a l * b (k - l)

/-- The weighted `ℓ¹` of an array on `S`. -/
def wl1 (q : ℕ) (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℝ) : ℝ :=
  ∑ k ∈ S, polyWt q k * a k

/-! ### Convolution of finitely supported coefficient families -/

theorem convolution_eq_sum {S : Finset (Fin n → ℤ)} {a b : (Fin n → ℤ) → ℂ}
    (ha : ∀ k ∉ S, a k = 0) (k : Fin n → ℤ) :
    convolution a b k = ∑ l ∈ S, a l * b (k - l) :=
  tsum_eq_sum fun l hl => by simp [ha l hl]

theorem norm_convolution_le_mconv {S : Finset (Fin n → ℤ)} {a b : (Fin n → ℤ) → ℂ}
    {ρ₁ ρ₂ : (Fin n → ℤ) → ℝ} (ha : ∀ k ∉ S, a k = 0) (ha' : ∀ k ∈ S, ‖a k‖ ≤ ρ₁ k)
    (hb : ∀ k, ‖b k‖ ≤ ρ₂ k) (k : Fin n → ℤ) :
    ‖convolution a b k‖ ≤ mconv S ρ₁ ρ₂ k := by
  rw [convolution_eq_sum ha]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [norm_mul]
  exact mul_le_mul (ha' l hl) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha' l hl))

theorem convolution_eq_zero_of_support {S₁ S₂ Big : Finset (Fin n → ℤ)} {a b : (Fin n → ℤ) → ℂ}
    (ha : ∀ k ∉ S₁, a k = 0) (hb : ∀ k ∉ S₂, b k = 0)
    (hBig : ∀ k ∈ S₁, ∀ l ∈ S₂, k + l ∈ Big) {k : Fin n → ℤ} (hk : k ∉ Big) :
    convolution a b k = 0 := by
  rw [convolution_eq_sum ha]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_cases h : k - l ∈ S₂
  · exact absurd (by simpa using hBig l hl (k - l) h) hk
  · simp [hb _ h]

/-- The weighted norm of a finitely supported family is at most the weighted sum of a bound. -/
theorem wNorm_le_wl1 {q : ℕ} {S : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    {ρ : (Fin n → ℤ) → ℝ} (ha : ∀ k ∉ S, a k = 0) (ha' : ∀ k ∈ S, ‖a k‖ ≤ ρ k) :
    wNorm (polyWt q) a ≤ wl1 q S ρ := by
  unfold wNorm wl1
  rw [tsum_eq_sum (s := S) fun k hk => by simp [ha k hk]]
  exact Finset.sum_le_sum fun k hk => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ha' k hk) ((isWeight_polyWt q).nonneg k)

theorem summableW_of_support {q : ℕ} {S : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : ∀ k ∉ S, a k = 0) : SummableW (polyWt q) a :=
  summable_of_ne_finset_zero (s := S) fun k hk => by simp [ha k hk]

/-- Bilinearity of the convolution of absolutely summable families. -/
theorem convolution_add_add {q : ℕ} {a a' b b' : (Fin n → ℤ) → ℂ}
    (ha : SummableW (polyWt q) a) (ha' : SummableW (polyWt q) a')
    (hb : SummableW (polyWt q) b) (hb' : SummableW (polyWt q) b') (k : Fin n → ℤ) :
    convolution (fun l => a l + a' l) (fun l => b l + b' l) k =
      convolution a b k + convolution a b' k + convolution a' b k + convolution a' b' k := by
  have hw := isWeight_polyWt (n := n) q
  have s1 := (summable_norm_convolution_wt hw ha hb k).of_norm
  have s2 := (summable_norm_convolution_wt hw ha hb' k).of_norm
  have s3 := (summable_norm_convolution_wt hw ha' hb k).of_norm
  have s4 := (summable_norm_convolution_wt hw ha' hb' k).of_norm
  unfold convolution
  rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3, ← ((s1.add s2).add s3).tsum_add s4]
  exact tsum_congr fun l => by ring

/-! ### The product -/

/-- **The product of two Fourier-majorant remainders** (level 1). -/
theorem FMaj.mul {q : ℕ} {win₁ win₂ win₃ Big : Finset (Fin n → ℤ)}
    {ρ₁ ρ₂ ρ₃ : (Fin n → ℤ) → ℝ} {σ₁ σ₂ σ₃ : ℝ} {R₁ R₂ : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (h₁ : FMaj n d q win₁ ρ₁ σ₁ R₁) (h₂ : FMaj n d q win₂ ρ₂ σ₂ R₂)
    (hw₂ : WinArr win₂ ρ₂) (hBig : ∀ k ∈ win₁, ∀ l ∈ win₂, k + l ∈ Big)
    (hρ₃ : ∀ k ∈ win₃, mconv win₁ ρ₁ ρ₂ k ≤ ρ₃ k)
    (hσ₃ : (∑ k ∈ Big \ win₃, polyWt q k * mconv win₁ ρ₁ ρ₂ k) +
      (wl1 q win₁ ρ₁ * σ₂ + σ₁ * wl1 q win₂ ρ₂ + σ₁ * σ₂) ≤ σ₃) :
    FMaj n d q win₃ ρ₃ σ₃ (fun θ u => R₁ θ u * R₂ θ u) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hR₁, hρ₁, hσ₁⟩ := h₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hR₂, hρ₂, hσ₂⟩ := h₂
  have hw := isWeight_polyWt (n := n) q
  -- the per-mode bound of `a₂` everywhere (zero off `win₂`)
  have ha₂all : ∀ v ∈ realCell d, ∀ k, ‖a₂ k v‖ ≤ ρ₂ k := fun v hv k => by
    by_cases hk : k ∈ win₂
    · exact hρ₂ k hk v hv
    · rw [ha₂ v hv k hk, norm_zero]; exact (hw₂ k).1
  set A : (Fin d → ℝ) → (Fin n → ℤ) → ℂ := fun v => convolution (fun k => a₁ k v) (fun k => a₂ k v)
  set Aoff : (Fin d → ℝ) → (Fin n → ℤ) → ℂ := fun v k => if k ∈ win₃ then 0 else A v k
  set a₃ : (Fin n → ℤ) → (Fin d → ℝ) → ℂ := fun k v => if k ∈ win₃ then A v k else 0
  set b₃ : (Fin n → ℤ) → (Fin d → ℝ) → ℂ := fun k v =>
    Aoff v k +
      convolution (fun k => a₁ k v) (fun k => b₂ k v) k +
      convolution (fun k => b₁ k v) (fun k => a₂ k v) k +
      convolution (fun k => b₁ k v) (fun k => b₂ k v) k
  have hA_supp : ∀ v ∈ realCell d, ∀ k ∉ Big, A v k = 0 := fun v hv k hk =>
    convolution_eq_zero_of_support (ha₁ v hv) (ha₂ v hv) hBig hk
  have hA_bd : ∀ v ∈ realCell d, ∀ k, ‖A v k‖ ≤ mconv win₁ ρ₁ ρ₂ k := fun v hv k =>
    norm_convolution_le_mconv (ha₁ v hv) (fun l hl => hρ₁ l hl v hv) (ha₂all v hv) k
  -- the off-window per-mode part, as a finitely supported family
  have hAoff_supp : ∀ v ∈ realCell d, ∀ k ∉ Big \ win₃, Aoff v k = 0 := by
    intro v hv k hk
    simp only [Aoff]
    split_ifs with h3
    · rfl
    · exact hA_supp v hv k (fun hB => hk (Finset.mem_sdiff.mpr ⟨hB, h3⟩))
  have hsa₁ := fun v hv => summableW_of_support (q := q) (ha₁ v hv)
  have hsa₂ := fun v hv => summableW_of_support (q := q) (ha₂ v hv)
  refine ⟨a₃, b₃, fun v hv k hk => by simp [a₃, hk], fun v hv => ?_, fun t v hv => ?_,
    fun k hk v hv => ?_, fun v hv => ?_⟩
  · -- summability of the ℓ¹ part
    have e0 := summableW_of_support (q := q) (hAoff_supp v hv)
    have e1 := (hsa₁ v hv).convolution hw (hb₂ v hv)
    have e2 := (hb₁ v hv).convolution hw (hsa₂ v hv)
    have e3 := (hb₁ v hv).convolution hw (hb₂ v hv)
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (hw.nonneg k))
      (fun k => ?_) (((e0.add e1).add e2).add e3)
    simp only [b₃]
    have : ‖Aoff v k + convolution (fun k => a₁ k v) (fun k => b₂ k v) k +
        convolution (fun k => b₁ k v) (fun k => a₂ k v) k +
        convolution (fun k => b₁ k v) (fun k => b₂ k v) k‖ ≤
        ‖Aoff v k‖ + ‖convolution (fun k => a₁ k v) (fun k => b₂ k v) k‖ +
        ‖convolution (fun k => b₁ k v) (fun k => a₂ k v) k‖ +
        ‖convolution (fun k => b₁ k v) (fun k => b₂ k v) k‖ := norm_add₄_le
    calc ‖Aoff v k + _ + _ + _‖ * polyWt q k ≤ (‖Aoff v k‖ + _ + _ + _) * polyWt q k :=
          mul_le_mul_of_nonneg_right this (hw.nonneg k)
      _ = _ := by ring
  · -- the representation: the product of the two series is the series of the convolution
    show R₁ (rθ t) (ru v) * R₂ (rθ t) (ru v) = fourierSum (fun k => a₃ k v + b₃ k v) (rθ t)
    rw [hR₁ t v hv, hR₂ t v hv]
    change fourierSum _ (fun j => (t j : ℂ)) * fourierSum _ (fun j => (t j : ℂ)) =
      fourierSum _ (fun j => (t j : ℂ))
    rw [fourierSum_mul_real (summable_norm_add (ha₁ v hv) (hb₁ v hv))
      (summable_norm_add (ha₂ v hv) (hb₂ v hv)) t]
    congr 1
    funext k
    rw [convolution_add_add (hsa₁ v hv) (hb₁ v hv) (hsa₂ v hv) (hb₂ v hv) k]
    simp only [a₃, b₃, A, Aoff]
    split_ifs <;> ring
  · -- the per-mode bound on the output window
    simp only [a₃, ite_eq_left hk]
    exact (hA_bd v hv k).trans (hρ₃ k hk)
  · -- the ℓ¹ bound
    have e0 := summableW_of_support (q := q) (hAoff_supp v hv)
    have e1 := (hsa₁ v hv).convolution hw (hb₂ v hv)
    have e2 := (hb₁ v hv).convolution hw (hsa₂ v hv)
    have e3 := (hb₁ v hv).convolution hw (hb₂ v hv)
    have n0 : wNorm (polyWt q) (Aoff v) ≤ ∑ k ∈ Big \ win₃, polyWt q k * mconv win₁ ρ₁ ρ₂ k :=
      wNorm_le_wl1 (hAoff_supp v hv) (fun k hk => by
        simp only [Aoff, ite_eq_right (Finset.mem_sdiff.mp hk).2]; exact hA_bd v hv k)
    have na₁ := wNorm_le_wl1 (q := q) (ha₁ v hv) (fun k hk => hρ₁ k hk v hv)
    have na₂ := wNorm_le_wl1 (q := q) (ha₂ v hv) (fun k hk => hρ₂ k hk v hv)
    have n1 := wNorm_convolution_le hw (hsa₁ v hv) (hb₂ v hv)
    have n2 := wNorm_convolution_le hw (hb₁ v hv) (hsa₂ v hv)
    have n3 := wNorm_convolution_le hw (hb₁ v hv) (hb₂ v hv)
    have hb₁0 : 0 ≤ wNorm (polyWt q) (fun k => b₁ k v) :=
      tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (hw.nonneg k)
    have hb₂0 : 0 ≤ wNorm (polyWt q) (fun k => b₂ k v) :=
      tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (hw.nonneg k)
    have ha₂0 : 0 ≤ wNorm (polyWt q) (fun k => a₂ k v) :=
      tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (hw.nonneg k)
    have hρ₁0 : 0 ≤ wl1 q win₁ ρ₁ := (tsum_nonneg fun k => mul_nonneg (norm_nonneg _)
      (hw.nonneg k)).trans na₁
    -- the triangle inequality in the weighted norm
    have tri : wNorm (polyWt q) (fun k => b₃ k v) ≤ wNorm (polyWt q) (Aoff v) +
        wNorm (polyWt q) (convolution (fun k => a₁ k v) (fun k => b₂ k v)) +
        wNorm (polyWt q) (convolution (fun k => b₁ k v) (fun k => a₂ k v)) +
        wNorm (polyWt q) (convolution (fun k => b₁ k v) (fun k => b₂ k v)) := by
      unfold wNorm
      rw [← e0.tsum_add e1, ← (e0.add e1).tsum_add e2, ← ((e0.add e1).add e2).tsum_add e3]
      refine Summable.tsum_le_tsum (fun k => ?_) ?_ (((e0.add e1).add e2).add e3)
      · simp only [b₃]
        have : ‖Aoff v k + convolution (fun k => a₁ k v) (fun k => b₂ k v) k +
            convolution (fun k => b₁ k v) (fun k => a₂ k v) k +
            convolution (fun k => b₁ k v) (fun k => b₂ k v) k‖ ≤
            ‖Aoff v k‖ + ‖convolution (fun k => a₁ k v) (fun k => b₂ k v) k‖ +
            ‖convolution (fun k => b₁ k v) (fun k => a₂ k v) k‖ +
            ‖convolution (fun k => b₁ k v) (fun k => b₂ k v) k‖ := norm_add₄_le
        calc ‖Aoff v k + _ + _ + _‖ * polyWt q k ≤ (‖Aoff v k‖ + _ + _ + _) * polyWt q k :=
              mul_le_mul_of_nonneg_right this (hw.nonneg k)
          _ = _ := by ring
      · refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (hw.nonneg k))
          (fun k => ?_) (((e0.add e1).add e2).add e3)
        simp only [b₃]
        have : ‖Aoff v k + convolution (fun k => a₁ k v) (fun k => b₂ k v) k +
            convolution (fun k => b₁ k v) (fun k => a₂ k v) k +
            convolution (fun k => b₁ k v) (fun k => b₂ k v) k‖ ≤
            ‖Aoff v k‖ + ‖convolution (fun k => a₁ k v) (fun k => b₂ k v) k‖ +
            ‖convolution (fun k => b₁ k v) (fun k => a₂ k v) k‖ +
            ‖convolution (fun k => b₁ k v) (fun k => b₂ k v) k‖ := norm_add₄_le
        calc ‖Aoff v k + _ + _ + _‖ * polyWt q k ≤ (‖Aoff v k‖ + _ + _ + _) * polyWt q k :=
              mul_le_mul_of_nonneg_right this (hw.nonneg k)
          _ = _ := by ring
    refine tri.trans (le_trans ?_ hσ₃)
    have c1 : wNorm (polyWt q) (convolution (fun k => a₁ k v) (fun k => b₂ k v)) ≤
        wl1 q win₁ ρ₁ * σ₂ :=
      n1.trans (mul_le_mul na₁ (hσ₂ v hv) hb₂0 hρ₁0)
    have c2 : wNorm (polyWt q) (convolution (fun k => b₁ k v) (fun k => a₂ k v)) ≤
        σ₁ * wl1 q win₂ ρ₂ :=
      n2.trans (mul_le_mul (hσ₁ v hv) na₂ ha₂0 (hb₁0.trans (hσ₁ v hv)))
    have c3 : wNorm (polyWt q) (convolution (fun k => b₁ k v) (fun k => b₂ k v)) ≤ σ₁ * σ₂ :=
      n3.trans (mul_le_mul (hσ₁ v hv) (hσ₂ v hv) hb₂0 (hb₁0.trans (hσ₁ v hv)))
    linarith [n0, c1, c2, c3]

end KAM.CertificateSharp.PackedTF
