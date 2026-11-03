/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Major
public import KAM.CertificateSharp.PackedTF.Deriv
public import KAM.Strip.FourierDerivative

/-!
# Trigonometric polynomials and their real-torus coefficients (HD-RUNG2, M1)

`IsTrig F S c`: `F θ = Σ_{k ∈ S} c_k e(k·θ)` with `c` vanishing off the finite key set `S`.
Then `torusCoeff (F ∘ real) = c` (`IsTrig.torusCoeff_eq`) and `F` is its own Fourier series at
real points (`IsTrig.eq_fourierSum`). The read-back function of a packed value (`pcFun`) is a
trigonometric polynomial on its layout's keys (`isTrig_pcFun`), so the pinned coefficient
functions of the majorant models have finitely supported, explicit Fourier coefficients.
-/

@[expose] public section

noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.CertificateSharp.Packed

variable {n : ℕ}

/-- `F` is the trigonometric polynomial with coefficients `c` on the key set `S`. -/
def IsTrig (F : (Fin n → ℂ) → ℂ) (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) : Prop :=
  (∀ k ∉ S, c k = 0) ∧ ∀ θ, F θ = ∑ k ∈ S, c k * character k θ

theorem continuous_character_real (k : Fin n → ℤ) :
    Continuous fun x : Fin n → ℝ => character k (fun j => (x j : ℂ)) :=
  (differentiable_character k).continuous.comp
    (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))

/-- Orthogonality: the coefficients of a character. -/
theorem torusCoeff_character_real (m k : Fin n → ℤ) :
    torusCoeff (fun x : Fin n → ℝ => character m (fun j => (x j : ℂ))) k =
      if m = k then 1 else 0 := by
  unfold torusCoeff
  have h : (fun x : Fin n → ℝ => character (-k) (fun j => (x j : ℂ)) *
      character m (fun j => (x j : ℂ))) =
      fun x : Fin n → ℝ => character (-k + m) (fun j => (x j : ℂ)) := by
    funext x
    exact character_mul _ _ _
  rw [h, torusAverage_character]
  by_cases hmk : m = k
  · simp [hmk]
  · have : -k + m ≠ 0 := fun h0 => hmk (by
      have := congrArg (· + k) h0
      simpa [add_comm, add_left_comm] using this)
    simp [this, hmk]

/-- The coefficients of a trigonometric polynomial. -/
theorem IsTrig.torusCoeff_eq {F : (Fin n → ℂ) → ℂ} {S : Finset (Fin n → ℤ)}
    {c : (Fin n → ℤ) → ℂ} (h : IsTrig F S c) (k : Fin n → ℤ) :
    torusCoeff (fun x : Fin n → ℝ => F (fun j => (x j : ℂ))) k = c k := by
  have e : (fun x : Fin n → ℝ => F (fun j => (x j : ℂ))) =
      fun x => ∑ l ∈ S, c l * character l (fun j => (x j : ℂ)) := funext fun x => h.2 _
  rw [e, torusCoeff_finset_sum_mul S (fun l => continuous_character_real l) c k]
  simp only [torusCoeff_character_real, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact (h.1 k hk).symm

/-- A trigonometric polynomial is its Fourier series at real points. -/
theorem IsTrig.eq_fourierSum {F : (Fin n → ℂ) → ℂ} {S : Finset (Fin n → ℤ)}
    {c : (Fin n → ℤ) → ℂ} (h : IsTrig F S c) (t : Fin n → ℝ) :
    F (rθ t) = fourierSum c (rθ t) := by
  rw [h.2, fourierSum, tsum_eq_sum (s := S) fun k hk => by simp [h.1 k hk]]

/-! ### Closure -/

theorem IsTrig.add {F G : (Fin n → ℂ) → ℂ} {S : Finset (Fin n → ℤ)} {c c' : (Fin n → ℤ) → ℂ}
    (hF : IsTrig F S c) (hG : IsTrig G S c') :
    IsTrig (fun θ => F θ + G θ) S (fun k => c k + c' k) :=
  ⟨fun k hk => by simp [hF.1 k hk, hG.1 k hk], fun θ => by
    show F θ + G θ = _
    rw [hF.2, hG.2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring⟩

theorem IsTrig.const_mul {F : (Fin n → ℂ) → ℂ} {S : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℂ}
    (hF : IsTrig F S c) (a : ℂ) : IsTrig (fun θ => a * F θ) S (fun k => a * c k) :=
  ⟨fun k hk => by simp [hF.1 k hk], fun θ => by
    show a * F θ = _
    rw [hF.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring⟩

theorem IsTrig.mono {F : (Fin n → ℂ) → ℂ} {S S' : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℂ}
    (hF : IsTrig F S c) (hS : S ⊆ S') : IsTrig F S' c :=
  ⟨fun k hk => hF.1 k (fun h => hk (hS h)), fun θ => by
    rw [hF.2, Finset.sum_subset hS fun k _ hk => by simp [hF.1 k hk]]⟩

/-- A finite character sum is a trigonometric polynomial on the image of its keys. -/
theorem isTrig_charSum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ)
    (κ : ι → (Fin n → ℤ)) :
    IsTrig (fun θ => ∑ i ∈ s, a i * character (κ i) θ) (s.image κ)
      (fun k => ∑ i ∈ s, if κ i = k then a i else 0) := by
  refine ⟨fun k hk => Finset.sum_eq_zero fun i hi => ?_, fun θ => ?_⟩
  · have hne : ¬ κ i = k := fun h => hk (Finset.mem_image.mpr ⟨i, hi, h⟩)
    simp [hne]
  · simp only [ite_mul, zero_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_image_of_mem κ hi]

/-- The slot sum of a layout is a trigonometric polynomial on the layout's keys. -/
theorem isTrig_slotSum (L : PackLayout) (dd : List ℤ) :
    IsTrig (slotSum L n dd) ((Finset.range dd.length).image fun i => certKeyFun n (keyOf L i))
      (fun k => ∑ i ∈ Finset.range dd.length,
        if certKeyFun n (keyOf L i) = k then (dd.getD i 0 : ℂ) else 0) := by
  have h := isTrig_charSum (n := n) (Finset.range dd.length) (fun i => (dd.getD i 0 : ℂ))
    (fun i => certKeyFun n (keyOf L i))
  exact ⟨h.1, fun θ => by rw [slotSum]; exact h.2 θ⟩

/-- The keys of slot data on a layout. -/
def slotKeys (L : PackLayout) (n : ℕ) (dd : List ℤ) : Finset (Fin n → ℤ) :=
  (Finset.range dd.length).image fun i => certKeyFun n (keyOf L i)

/-- The Fourier coefficient of slot data at a key. -/
def slotCoef (L : PackLayout) (n : ℕ) (dd : List ℤ) (k : Fin n → ℤ) : ℂ :=
  ∑ i ∈ Finset.range dd.length, if certKeyFun n (keyOf L i) = k then (dd.getD i 0 : ℂ) else 0

/-- **The read-back function of a packed value is a trigonometric polynomial** on its keys. -/
theorem isTrig_pcFun (L : PackLayout) (x : PC) :
    IsTrig (pcFun L n x)
      (slotKeys L n (unpackSlots L.width L.denseLen x.re) ∪
        slotKeys L n (unpackSlots L.width L.denseLen x.im))
      (fun k => slotCoef L n (unpackSlots L.width L.denseLen x.re) k +
        Complex.I * slotCoef L n (unpackSlots L.width L.denseLen x.im) k) :=
  ((isTrig_slotSum L _).mono Finset.subset_union_left).add
    (((isTrig_slotSum L _).mono Finset.subset_union_right).const_mul Complex.I)

end KAM.CertificateSharp.PackedTF
