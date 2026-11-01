/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Block

/-!
# Whole Taylor × Fourier models from the coefficient blocks

`TFModel … N r f`: the coefficient nodes `N k` (`k < M`) enclose coefficient functions `φ k`, and
`f` is within `val r` of their Taylor polynomial on `T_ρ × D(1)`. Each combinator below turns the
per-coefficient kernel blocks of `Block.lean` (checked one process at a time) into the model of
the result:

* `TFModel.mul` (the coefficient blocks of every output and the remainder block, with the table
  checks `partOk`, `pgOk`), `TFModel.add`, `TFModel.affz` (`z/2^P ± f`), `TFModel.shift0`
  (`f + z/2^P`, only the constant coefficient changes), `TFModel.scalez` (`(z/2^P) f`);
* `TFModel.cand`: a candidate (`jCand`, every coefficient passing `boxOk`) models its own
  Taylor polynomial exactly;
* `TFModel.inv`, `TFModel.sqrt`: the residual witnesses;
* `TFModel.bound`: the per-cell bound `sup |f| ≤ η` on `T_ρ × D(s)`.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

variable {α : Type} [CertArith α] [LawfulCertArith α] {n : ℕ} {W : CertWeight} {jb : JBook}
  {d M : ℕ} {mons : ℕ → List ℕ}

/-- A Taylor × Fourier model of `f` by the coefficient nodes `N` and the remainder `r`. -/
def TFModel (n : ℕ) (W : CertWeight) (jb : JBook) (d M : ℕ) (mons : ℕ → List ℕ) (N : ℕ → JNode α)
    (r : α) (f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) : Prop :=
  ∃ φ : ℕ → (Fin n → ℂ) → ℂ, (∀ k < M, JEnc n W jb (N k) (φ k)) ∧ TFRep n d W.rho M mons φ (val r) f

omit [LawfulCertArith α] in
theorem TFModel.congr {N : ℕ → JNode α} {r : α} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (h : TFModel n W jb d M mons N r f)
    (hfg : ∀ θ ∈ complexStrip n W.rho, ∀ u ∈ polyDisc d 1, f θ u = g θ u) :
    TFModel n W jb d M mons N r g := by
  obtain ⟨φ, hN, hT⟩ := h
  exact ⟨φ, hN, hT.congr hfg⟩

/-- **Product.** -/
theorem TFModel.mul {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    (hpart : partOk M ((List.range M).flatMap pg ++ tl) = true) (hpg : pgOk d M mons pg = true)
    {nA nB nC : ℕ → JNode α} {rA rB rC : α} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModel n W jb d M mons nA rA f) (hg : TFModel n W jb d M mons nB rB g)
    (hC : ∀ k < M, tfCoefOk n W jb ((pg k).map fun p => (nA p.1, nB p.2)) (nC k) = true)
    (hR : tfRadOk M tl ((List.range M).map nA) ((List.range M).map nB) rA rB rC = true) :
    TFModel n W jb d M mons nC rC (fun θ u => f θ u * g θ u) := by
  obtain ⟨φ, hA, hfT⟩ := hf
  obtain ⟨ψ, hB, hgT⟩ := hg
  obtain ⟨h1, h2⟩ := tfMul_sound hW B hpart hpg hA hB hfT hgT hC hR
  exact ⟨_, h1, h2⟩

/-- **Sum.** -/
theorem TFModel.add {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {nA nB nC : ℕ → JNode α} {rA rB : α} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModel n W jb d M mons nA rA f) (hg : TFModel n W jb d M mons nB rB g)
    (hC : ∀ k < M, tfAddOk n W jb (nA k) (nB k) (nC k) = true) :
    TFModel n W jb d M mons nC (upAdd rA rB) (fun θ u => f θ u + g θ u) := by
  obtain ⟨φ, hA, hfT⟩ := hf
  obtain ⟨ψ, hB, hgT⟩ := hg
  exact ⟨_, fun k hk => tfAddOk_sound hW B (hA k hk) (hB k hk) (hC k hk),
    (hfT.add hgT).mono_rad (LawfulCertArith.upAdd_ge _ _)⟩

theorem monoVal_zero_of_deg {d : ℕ} {m : List ℕ} (h : monoDeg d m = 0) (u : Fin d → ℂ) :
    monoVal m u = 1 := by
  unfold monoVal
  refine Finset.prod_eq_one fun j _ => ?_
  have : m.getD j 0 = 0 := by
    unfold monoDeg at h
    exact (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ _)
  rw [this, pow_zero]

/-- `tfPoly` of a constant at the monomial `0` plus `± φ`. -/
theorem tfPoly_aff (hM : 0 < M) (h0 : monoDeg d (mons 0) = 0) (c : ℂ) (neg : Bool)
    (φ : ℕ → (Fin n → ℂ) → ℂ) (θ : Fin n → ℂ) (u : Fin d → ℂ) :
    tfPoly M mons (fun k θ => (if k = 0 then c else 0) + (if neg then -φ k θ else φ k θ)) θ u =
      c + (if neg then -tfPoly M mons φ θ u else tfPoly M mons φ θ u) := by
  unfold tfPoly
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [hk])
    (fun h => absurd (Finset.mem_range.mpr hM) h)]
  simp only [↓reduceIte, monoVal_zero_of_deg h0, mul_one]
  cases neg <;> simp [Finset.sum_neg_distrib]

/-- **`z/2^P ± f`** (`z` at the constant monomial `0`, `0` elsewhere). -/
theorem TFModel.affz {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    (hM : 0 < M) (h0 : monoDeg d (mons 0) = 0) {z : ℤ} {neg : Bool} {nA nC : ℕ → JNode α} {r : α}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hf : TFModel n W jb d M mons nA r f)
    (hC : ∀ k < M, tfAffZOk n W jb (if k = 0 then z else 0) neg (nA k) (nC k) = true) :
    TFModel n W jb d M mons nC r
      (fun θ u => (z : ℂ) / 2 ^ jb.P + (if neg then -f θ u else f θ u)) := by
  obtain ⟨φ, hA, hT⟩ := hf
  refine ⟨fun k θ => (if k = 0 then (z : ℂ) / 2 ^ jb.P else 0) +
      (if neg then -φ k θ else φ k θ), fun k hk => ?_, fun θ hθ u hu => ?_⟩
  · have := tfAffZOk_sound hW B (hA k hk) (hC k hk)
    refine PEnc.congr this fun θ _ => ?_
    by_cases hk0 : k = 0 <;> simp [hk0]
  · rw [tfPoly_aff hM h0]
    have := hT θ hθ u hu
    cases neg
    · simpa using this
    · simp only [↓reduceIte]
      rw [show (z : ℂ) / 2 ^ jb.P + -f θ u - ((z : ℂ) / 2 ^ jb.P + -tfPoly M mons φ θ u) =
        -(f θ u - tfPoly M mons φ θ u) by ring, norm_neg]
      exact this

/-- **`f + z/2^P`**: only the constant coefficient changes (`c0`); the others are `f`'s own. -/
theorem TFModel.shift0 {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    (hM : 0 < M) (h0 : monoDeg d (mons 0) = 0) {z : ℤ} {nA : ℕ → JNode α} {c0 : JNode α} {r : α}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hf : TFModel n W jb d M mons nA r f)
    (hC : tfAffZOk n W jb z false (nA 0) c0 = true) :
    TFModel n W jb d M mons (fun k => if k = 0 then c0 else nA k) r
      (fun θ u => (z : ℂ) / 2 ^ jb.P + f θ u) := by
  obtain ⟨φ, hA, hT⟩ := hf
  refine ⟨fun k θ => (if k = 0 then (z : ℂ) / 2 ^ jb.P else 0) + φ k θ, fun k hk => ?_,
    fun θ hθ u hu => ?_⟩
  · by_cases hk0 : k = 0
    · subst hk0
      have := tfAffZOk_sound hW B (hA 0 hk) hC
      simpa using this
    · simpa [hk0] using hA k hk
  · have := tfPoly_aff (n := n) hM h0 ((z : ℂ) / 2 ^ jb.P) false φ θ u
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    rw [this]
    simpa using hT θ hθ u hu

/-- **`(z/2^P) f`.** -/
theorem TFModel.scalez {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {z : ℤ} {nA nC : ℕ → JNode α} {r rC : α} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModel n W jb d M mons nA r f)
    (hC : ∀ k < M, tfScaleZOk n W jb z (nA k) (nC k) = true)
    (hr : ble (upMul (ofRatUp ((z.natAbs : ℚ) / 2 ^ jb.P)) r) rC = true) :
    TFModel n W jb d M mons nC rC (fun θ u => (z : ℂ) / 2 ^ jb.P * f θ u) := by
  obtain ⟨φ, hA, hT⟩ := hf
  refine ⟨_, fun k hk => tfScaleZOk_sound hW B (hA k hk) (hC k hk),
    (hT.smul ((z : ℂ) / 2 ^ jb.P)).mono_rad ?_⟩
  have hr0 : 0 ≤ val r :=
    (norm_nonneg _).trans (hT 0 (zero_mem_strip hW) 0 (fun j => by simp))
  have hq := LawfulCertArith.ofRatUp_ge (α := α) ((z.natAbs : ℚ) / 2 ^ jb.P)
  have hc : ‖(z : ℂ) / 2 ^ jb.P‖ = (((z.natAbs : ℚ) / 2 ^ jb.P : ℚ) : ℝ) := by
    rw [norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_intCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hc]
  refine (mul_le_mul_of_nonneg_right hq hr0).trans ?_
  exact (LawfulCertArith.upMul_ge _ _ ((by rw [← hc]; exact norm_nonneg _ : (0 : ℝ) ≤ _).trans hq)
    hr0).trans (LawfulCertArith.ble_sound _ _ hr)

/-- **A candidate**: every coefficient passing `boxOk` models its own polynomial exactly. -/
theorem TFModel.cand {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {x : ℕ → PC}
    (hx : ∀ k < M, boxOk jb.Lb jb.lb (x k).re = true ∧ boxOk jb.Lb jb.lb (x k).im = true) :
    ∃ φ : ℕ → (Fin n → ℂ) → ℂ, (∀ k < M, JEnc n W jb (jCand W jb (x k) : JNode α) (φ k)) ∧
      TFRep n d W.rho M mons φ (val (ofInt 0 : α)) (tfPoly M mons φ) := by
  have h : ∀ k, ∃ G : (Fin n → ℂ) → ℂ, k < M → JEnc n W jb (jCand W jb (x k) : JNode α)
      (fun θ => G θ / 2 ^ jb.P) := by
    intro k
    by_cases hk : k < M
    · obtain ⟨G, -, hG⟩ := jCand_rep (α := α) hW B (hx k hk).1 (hx k hk).2
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose G hG using h
  exact ⟨fun k θ => G k θ / 2 ^ jb.P, fun k hk => hG k hk,
    fun θ _ u _ => by simp [LawfulCertArith.val_ofInt]⟩

/-- **`1/f`** on a candidate `y` (coefficient functions `φY`): the residual model of
`1 - f y`. -/
theorem TFModel.inv {sw Nw : ℕ} (hW : checkWeight W sw Nw = true)
    {nE nY : ℕ → JNode α} {φY : ℕ → (Fin n → ℂ) → ℂ} {rE out : α} {c : ℚ}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hE : TFModel n W jb d M mons nE rE (fun θ u => 1 - f θ u * tfPoly M mons φY θ u))
    (hNY : ∀ k < M, JEnc n W jb (nY k) (φY k))
    (h : tfInvOk M ((List.range M).map nE) rE ((List.range M).map nY) c out = true) :
    TFModel n W jb d M mons nY out (fun θ u => (f θ u)⁻¹) := by
  obtain ⟨φE, hN, hT⟩ := hE
  have hat : ∀ (N : ℕ → JNode α) k, k < M → nodeAt ((List.range M).map N) k = N k := by
    intro N k hk
    simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_range hk]
  exact ⟨φY, hNY, tfInvOk_sound hW hT (fun k hk => by rw [hat nE k hk]; exact hN k hk)
    (fun k hk => by rw [hat nY k hk]; exact hNY k hk) h⟩

/-- **`sqrt f`** on a candidate `y` (coefficient functions `φY`). -/
theorem TFModel.sqrt {sw Nw : ℕ} (hW : checkWeight W sw Nw = true)
    {nA nS nE nY : ℕ → JNode α} {φY : ℕ → (Fin n → ℂ) → ℂ} {rA rS rE out : α}
    {cA c1 cS s0 : ℚ} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hA : TFModel n W jb d M mons nA rA (fun θ u => f θ u - (cA : ℂ)))
    (hS : TFModel n W jb d M mons nS rS (fun θ u => tfPoly M mons φY θ u - (cS : ℂ)))
    (hE : TFModel n W jb d M mons nE rE (fun θ u => tfPoly M mons φY θ u ^ 2 - f θ u))
    (hNY : ∀ k < M, JEnc n W jb (nY k) (φY k))
    (h : tfSqrtOk M ((List.range M).map nA) rA ((List.range M).map nS) rS ((List.range M).map nE)
      rE cA c1 cS s0 out = true) :
    TFModel n W jb d M mons nY out (fun θ u => sqrtE (f θ u)) := by
  obtain ⟨φA, hNA, hAT⟩ := hA
  obtain ⟨φS, hNS, hST⟩ := hS
  obtain ⟨φE, hNE, hET⟩ := hE
  have hat : ∀ (N : ℕ → JNode α) k, k < M → nodeAt ((List.range M).map N) k = N k := by
    intro N k hk
    simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_range hk]
  exact ⟨φY, hNY, tfSqrtOk_sound hW hAT (fun k hk => by rw [hat nA k hk]; exact hNA k hk) hST
    (fun k hk => by rw [hat nS k hk]; exact hNS k hk) hET
    (fun k hk => by rw [hat nE k hk]; exact hNE k hk) h⟩

/-- **The per-cell bound.** -/
theorem TFModel.bound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {N : ℕ → JNode α} {r : α}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hf : TFModel n W jb d M mons N r f) {s η : ℚ}
    (h : tfBoundOk d M mons ((List.range M).map N) r s η = true) {θ : Fin n → ℂ}
    (hθ : θ ∈ complexStrip n W.rho) {u : Fin d → ℂ} (hu : u ∈ polyDisc d s) : ‖f θ u‖ ≤ η := by
  obtain ⟨φ, hN, hT⟩ := hf
  have hat : ∀ k, k < M → nodeAt ((List.range M).map N) k = N k := by
    intro k hk
    simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_range hk]
  exact tfBoundOk_sound hW hT (fun k hk => by rw [hat k hk]; exact hN k hk) h hθ hu

end KAM.CertificateSharp.PackedTF
