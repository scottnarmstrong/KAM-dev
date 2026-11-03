/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.MajorPin

/-!
# Helpers for the pinned product (HD-RUNG2, M1)

* `tfPoly_mul_split`: the product of two Taylor polynomials regrouped by the product tables
  (`partOk`, `pgOk`): the degree-`≤ D` outputs plus the truncated pairs (restated from the proof
  of `TFRep.mul`).
* `IsTrig.mul`: the product of two trigonometric polynomials is the trigonometric polynomial of
  the convolution of their coefficients, on any key set containing the sums of their keys.
-/

@[expose] public section

noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.CertificateSharp.Packed KAM.Fourier

variable {n d M : ℕ} {mons : ℕ → List ℕ}

/-- The product of two Taylor polynomials, regrouped by the tables. -/
theorem tfPoly_mul_split {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    (hpart : partOk M ((List.range M).flatMap pg ++ tl) = true) (hpg : pgOk d M mons pg = true)
    (φ ψ : ℕ → (Fin n → ℂ) → ℂ) (θ : Fin n → ℂ) (u : Fin d → ℂ) :
    tfPoly M mons φ θ u * tfPoly M mons ψ θ u = tfPoly M mons (tfMulCoef pg φ ψ) θ u +
      (tl.map fun p => φ p.1 θ * ψ p.2 θ * (monoVal (mons p.1) u * monoVal (mons p.2) u)).sum := by
  let c : ℕ × ℕ → ℂ := fun p => φ p.1 θ * ψ p.2 θ * (monoVal (mons p.1) u * monoVal (mons p.2) u)
  have h1 : tfPoly M mons φ θ u * tfPoly M mons ψ θ u =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, c (i, j) := by
    simp only [tfPoly, Finset.sum_mul_sum, c]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, ← partOk_sum hpart c, List.map_append, List.sum_append, flatMap_sum]
  congr 1
  unfold tfPoly tfMulCoef
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simp only [pgOk, List.all_eq_true, List.mem_range] at hpg
  simp only [c]
  rw [monoVal_of_sumOk (hpg k (Finset.mem_range.mp hk) p hp) u]

/-- Complex convolution of coefficient arrays over `S`. -/
def cconv (S : Finset (Fin n → ℤ)) (a b : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ) : ℂ :=
  ∑ l ∈ S, a l * b (k - l)

/-- **The product of two trigonometric polynomials.** -/
theorem IsTrig.mul {F G : (Fin n → ℂ) → ℂ} {S S' Big : Finset (Fin n → ℤ)}
    {c c' : (Fin n → ℤ) → ℂ} (hF : IsTrig F S c) (hG : IsTrig G S' c')
    (hBig : ∀ k ∈ S, ∀ l ∈ S', k + l ∈ Big) :
    IsTrig (fun θ => F θ * G θ) Big (cconv S c c') := by
  classical
  refine ⟨fun m hm => Finset.sum_eq_zero fun k hk => ?_, fun θ => ?_⟩
  · by_cases h : m - k ∈ S'
    · exact absurd (by simpa using hBig k hk (m - k) h) hm
    · simp [hG.1 _ h]
  · show F θ * G θ = _
    rw [hF.2, hG.2, Finset.sum_mul_sum]
    unfold cconv
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    -- Σ_{l ∈ S'} c k c' l e_k e_l = Σ_{m ∈ Big} c k c' (m - k) e_m
    have e : ∀ l, c k * character k θ * (c' l * character l θ) =
        c k * c' l * character (k + l) θ := fun l => by rw [← character_mul]; ring
    simp_rw [e]
    symm
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun l hl => hBig k hk l hl)
      (fun m _ hm => by
        have : m - k ∉ S' := fun h => hm (Finset.mem_image.mpr ⟨m - k, h, by abel⟩)
        simp [hG.1 _ this])]
    rw [Finset.sum_image fun l _ l' _ h => by simpa using h]
    exact Finset.sum_congr rfl fun l _ => by rw [add_sub_cancel_left]

theorem IsTrig.sub {F G : (Fin n → ℂ) → ℂ} {S : Finset (Fin n → ℤ)} {c c' : (Fin n → ℤ) → ℂ}
    (hF : IsTrig F S c) (hG : IsTrig G S c') :
    IsTrig (fun θ => F θ - G θ) S (fun k => c k - c' k) :=
  ⟨fun k hk => by simp [hF.1 k hk, hG.1 k hk], fun θ => by
    show F θ - G θ = _
    rw [hF.2, hG.2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring⟩

theorem IsTrig.zero (S : Finset (Fin n → ℤ)) : IsTrig (fun _ => (0 : ℂ)) S (fun _ => 0) :=
  ⟨fun _ _ => rfl, fun _ => by simp⟩

/-- Sums over a list. -/
theorem IsTrig.listSum {β : Type*} (l : List β) {F : β → (Fin n → ℂ) → ℂ} {S : Finset (Fin n → ℤ)}
    {c : β → (Fin n → ℤ) → ℂ} (h : ∀ p ∈ l, IsTrig (F p) S (c p)) :
    IsTrig (fun θ => (l.map fun p => F p θ).sum) S (fun k => (l.map fun p => c p k).sum) := by
  induction l with
  | nil => simpa using IsTrig.zero (n := n) S
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x (List.mem_cons_self ..)).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

/-! ### The pinned models and the product spec (v4) -/

/-- **A pinned majorant model**: `f` is the pinned polynomial plus an `FMaj` remainder. -/
def TFPinM (jb : JBook) (M : ℕ) (mons : ℕ → List ℕ) (x : ℕ → PC) (q : ℕ)
    (win : Finset (Fin n → ℤ)) (ρ : (Fin n → ℤ) → ℝ) (σ : ℝ)
    (f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) : Prop :=
  FMaj n d q win ρ σ (fun θ u => f θ u - pinPoly (d := d) n jb M mons x θ u)

/-- The degree-class array `A_e(k) = Σ_{i<M, |mons i| = e} |x̂_i(k)|`. -/
def absDeg (jb : JBook) (M : ℕ) (mons : ℕ → List ℕ) (x : ℕ → PC) (e : ℕ) (k : Fin n → ℤ) : ℝ :=
  ∑ i ∈ Finset.range M, if monoDeg d (mons i) = e then ‖pinCoef (n := n) jb x i k‖ else 0

/-- The product's per-mode bound (everything but the cross terms with `ℓ¹` parts). -/
def mulPerMode (jb : JBook) (M : ℕ) (mons : ℕ → List ℕ) (D : ℕ) (pg : ℕ → List (ℕ × ℕ))
    (Bx win : Finset (Fin n → ℤ)) (xA xB xC : ℕ → PC) (ρA ρB : (Fin n → ℤ) → ℝ)
    (k : Fin n → ℤ) : ℝ :=
  mconv Bx (absAll jb M xA) ρB k + mconv Bx (absAll jb M xB) ρA k + mconv win ρA ρB k +
    (∑ e₁ ∈ Finset.range (D + 1), ∑ e₂ ∈ Finset.range (D + 1),
      if D < e₁ + e₂ then
        mconv Bx (absDeg (d := d) jb M mons xA e₁) (absDeg (d := d) jb M mons xB e₂) k
      else 0) +
    ∑ t ∈ Finset.range M, ‖((pg t).map fun p : ℕ × ℕ => cconv Bx (pinCoef jb xA p.1)
        (pinCoef jb xB p.2) k).sum - pinCoef jb xC t k‖

/-- **The product spec** (v4; AUDIT-HD-RUNG2-M0a-v3 C-A, C-B). -/
structure MulSpec (jb : JBook) (M : ℕ) (mons : ℕ → List ℕ) (D q : ℕ) (pg : ℕ → List (ℕ × ℕ))
    (tl : List (ℕ × ℕ)) (Bx win Big : Finset (Fin n → ℤ)) (xA xB xC : ℕ → PC)
    (ρA ρB ρC : (Fin n → ℤ) → ℝ) (σA σB σC : ℝ) : Prop where
  degs : ∀ t < M, monoDeg d (mons t) ≤ D
  tables : partOk M ((List.range M).flatMap pg ++ tl) = true ∧ pgOk d M mons pg = true ∧
    ∀ p ∈ tl, D < monoDeg d (mons p.1) + monoDeg d (mons p.2)
  supp : PinSupp jb M xA Bx ∧ PinSupp jb M xB Bx ∧ PinSupp jb M xC Bx
  arrs : WinArr win ρA ∧ WinArr win ρB
  big : Bx ∪ win ⊆ Big ∧ ∀ k ∈ Bx ∪ win, ∀ l ∈ Bx ∪ win, k + l ∈ Big
  win_le : ∀ k ∈ win, mulPerMode (d := d) jb M mons D pg Bx win xA xB xC ρA ρB k ≤ ρC k
  tail_le : (∑ k ∈ Big \ win, polyWt q k *
      mulPerMode (d := d) jb M mons D pg Bx win xA xB xC ρA ρB k) +
    (wl1 q Bx (absAll jb M xA) * σB + σA * wl1 q Bx (absAll jb M xB) + wl1 q win ρA * σB +
      σA * wl1 q win ρB + σA * σB) ≤ σC

end KAM.CertificateSharp.PackedTF
