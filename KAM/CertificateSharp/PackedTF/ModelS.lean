/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Deriv
public import KAM.CertificateSharp.PackedTF.Model

/-!
# Taylor × Fourier models on a narrower strip, pins and derivatives

The order-2 identity terms differentiate the models in the angles and in the slow variables. A
derivative of a remainder is bounded by a Cauchy estimate on a smaller domain: a narrower strip
`T_{ρ'}` (angles) or the polydisc `D(s)`, rescaled to `D(1)` (slow variables, `f(θ, s v)`). So
the models of this file carry their own strip `ρ ≤ W.rho` (`TFModelS`; `TFModel` is the case
`ρ = W.rho`), and the slow variables are rescaled by `TFModelS.rescale`.

* `TFModelS.mul`, `.add`, `.affz`, `.scaleQ`, `.bound`: the blocks of `Block.lean` on `T_ρ`;
* `TFModelS.pin`: the coefficient radii move into the remainder; the model becomes `TFPin`, an
  exact packed polynomial (`pcFun`) plus a remainder;
* `TFPin.model`: a pinned polynomial with pinned norm bounds (`candPinOk`) is a model again;
* `TFPin.dLam_of_rem`, `TFPin.dU_of_rem`: **conditional helpers.** The derivative of the
  polynomial part is exact (`Deriv.lean`); the derivative of the remainder is a hypothesis `hR`, to
  be discharged by a Cauchy estimate (the consumer's lemma, kamx-hd11964) from the model's
  remainder on the larger domain. They never stand in for that estimate.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

variable {α : Type} [CertArith α] {n : ℕ} {W : CertWeight} {jb : JBook} {d M : ℕ}
  {mons : ℕ → List ℕ}

/-- A Taylor × Fourier model on the strip `T_ρ` (nodes enclosed on `T_{W.rho}`). -/
def TFModelS (n : ℕ) (W : CertWeight) (jb : JBook) (ρ : ℝ) (d M : ℕ) (mons : ℕ → List ℕ)
    (N : ℕ → JNode α) (r : α) (f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) : Prop :=
  ∃ φ : ℕ → (Fin n → ℂ) → ℂ, (∀ k < M, JEnc n W jb (N k) (φ k)) ∧ TFRep n d ρ M mons φ (val r) f

/-- A pinned model: the exact packed polynomial of `x` plus a remainder `r` on `T_ρ × D(1)`. -/
def TFPin (n : ℕ) (jb : JBook) (ρ : ℝ) (d M : ℕ) (mons : ℕ → List ℕ) (x : ℕ → PC) (r : ℝ)
    (f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) : Prop :=
  TFRep n d ρ M mons (fun k θ => pcFun jb.Lb n (x k) θ / 2 ^ jb.P) r f

/-- The exact polynomial of a pinned model. -/
def pinPoly (n : ℕ) (jb : JBook) (M : ℕ) (mons : ℕ → List ℕ) (x : ℕ → PC) :
    (Fin n → ℂ) → (Fin d → ℂ) → ℂ :=
  fun θ u => tfPoly M mons (fun k θ => pcFun jb.Lb n (x k) θ / 2 ^ jb.P) θ u

theorem TFModel.toS {N : ℕ → JNode α} {r : α} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (h : TFModel n W jb d M mons N r f) : TFModelS n W jb W.rho d M mons N r f := h

theorem strip_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') {θ : Fin n → ℂ} (hθ : θ ∈ complexStrip n ρ) :
    θ ∈ complexStrip n ρ' := fun i => (hθ i).trans_le h

theorem zero_mem_strip' {ρ : ℝ} (h : 0 < ρ) : (0 : Fin n → ℂ) ∈ complexStrip n ρ := fun i => by
  simpa using h

theorem TFModelS.mono_strip {ρ ρ' : ℝ} (h : ρ' ≤ ρ) {N : ℕ → JNode α} {r : α}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hf : TFModelS n W jb ρ d M mons N r f) :
    TFModelS n W jb ρ' d M mons N r f := by
  obtain ⟨φ, hN, hT⟩ := hf
  exact ⟨φ, hN, fun θ hθ u hu => hT θ (strip_mono h hθ) u hu⟩

theorem TFModelS.congr {ρ : ℝ} {N : ℕ → JNode α} {r : α} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (h : TFModelS n W jb ρ d M mons N r f)
    (hfg : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1, f θ u = g θ u) :
    TFModelS n W jb ρ d M mons N r g := by
  obtain ⟨φ, hN, hT⟩ := h
  exact ⟨φ, hN, hT.congr hfg⟩

section Sound

variable [LawfulCertArith α] {pe : PiEnclosure α} {cfg : ModelConfig α}

omit [LawfulCertArith α] in
theorem TFModelS.rad_nonneg {ρ : ℝ} (hρ0 : 0 < ρ) {N : ℕ → JNode α} {r : α}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (h : TFModelS n W jb ρ d M mons N r f) : 0 ≤ val r := by
  obtain ⟨φ, -, hT⟩ := h
  exact (norm_nonneg _).trans (hT 0 (zero_mem_strip' hρ0) 0 (fun j => by simp))

/-- **Product** on `T_ρ`. -/
theorem TFModelS.mul {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {ρ : ℝ} (hρ : ρ ≤ W.rho) (hρ0 : 0 < ρ) {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    (hpart : partOk M ((List.range M).flatMap pg ++ tl) = true) (hpg : pgOk d M mons pg = true)
    {nA nB nC : ℕ → JNode α} {rA rB rC : α} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModelS n W jb ρ d M mons nA rA f) (hg : TFModelS n W jb ρ d M mons nB rB g)
    (hC : ∀ k < M, tfCoefOk n W jb ((pg k).map fun p => (nA p.1, nB p.2)) (nC k) = true)
    (hR : tfRadOk M tl ((List.range M).map nA) ((List.range M).map nB) rA rB rC = true) :
    TFModelS n W jb ρ d M mons nC rC (fun θ u => f θ u * g θ u) := by
  have hr0 := hf.rad_nonneg hρ0
  have hs0 := hg.rad_nonneg hρ0
  obtain ⟨φ, hA, hfT⟩ := hf
  obtain ⟨ψ, hB, hgT⟩ := hg
  have hmem : ∀ k < M, ∀ p ∈ pg k, p.1 < M ∧ p.2 < M := fun k hk p hp =>
    partOk_mem hpart (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hp⟩))
  refine ⟨tfMulCoef pg φ ψ, fun k hk => ?_, ?_⟩
  · have h2 : List.Forall₂ (fun p q => JEnc n W jb p.1 q.1 ∧ JEnc n W jb p.2 q.2)
        ((pg k).map fun p => (nA p.1, nB p.2)) ((pg k).map fun p => (φ p.1, ψ p.2)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun p hp => ⟨hA _ (hmem k hk p hp).1, hB _ (hmem k hk p hp).2⟩
    have := tfCoefOk_sound hW B h2 (hC k hk)
    refine PEnc.congr this fun θ _ => ?_
    simp only [tfMulCoef, List.map_map]
    rfl
  · have ha : CoefBd n ρ M φ (fun i => val (((List.range M).map nA).map nodeBd |>.getD i
        (ofInt 0))) := fun i hi θ hθ => by
      show _ ≤ val ((((List.range M).map nA).map nodeBd).getD i (ofInt 0))
      rw [getD_map_nodeBd nA hi]
      exact JEnc.norm_le_bd (hA i hi) (strip_mono hρ hθ)
    have hb : CoefBd n ρ M ψ (fun j => val (((List.range M).map nB).map nodeBd |>.getD j
        (ofInt 0))) := fun j hj θ hθ => by
      show _ ≤ val ((((List.range M).map nB).map nodeBd).getD j (ofInt 0))
      rw [getD_map_nodeBd nB hj]
      exact JEnc.norm_le_bd (hB j hj) (strip_mono hρ hθ)
    refine (TFRep.mul hpart hpg hfT hgT ha hb).mono_rad ((tfMulRadUp_ge (fun p hp =>
      partOk_mem hpart (List.mem_append_right _ hp)) (fun i hi => ?_) (fun j hj => ?_) hr0
      hs0).trans (LawfulCertArith.ble_sound _ _ hR))
    · rw [getD_map_nodeBd nA hi]
      exact JEnc.bd_nonneg hW (hA i hi)
    · rw [getD_map_nodeBd nB hj]
      exact JEnc.bd_nonneg hW (hB j hj)

/-- **Sum** on `T_ρ`. -/
theorem TFModelS.add {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {ρ : ℝ} {nA nB nC : ℕ → JNode α} {rA rB : α} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModelS n W jb ρ d M mons nA rA f) (hg : TFModelS n W jb ρ d M mons nB rB g)
    (hC : ∀ k < M, tfAddOk n W jb (nA k) (nB k) (nC k) = true) :
    TFModelS n W jb ρ d M mons nC (upAdd rA rB) (fun θ u => f θ u + g θ u) := by
  obtain ⟨φ, hA, hfT⟩ := hf
  obtain ⟨ψ, hB, hgT⟩ := hg
  exact ⟨_, fun k hk => tfAddOk_sound hW B (hA k hk) (hB k hk) (hC k hk),
    (hfT.add hgT).mono_rad (LawfulCertArith.upAdd_ge _ _)⟩

/-- **`z/2^P ± f`** on `T_ρ`. -/
theorem TFModelS.affz {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {ρ : ℝ} (hM : 0 < M) (h0 : monoDeg d (mons 0) = 0) {z : ℤ} {neg : Bool}
    {nA nC : ℕ → JNode α} {r : α} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModelS n W jb ρ d M mons nA r f)
    (hC : ∀ k < M, tfAffZOk n W jb (if k = 0 then z else 0) neg (nA k) (nC k) = true) :
    TFModelS n W jb ρ d M mons nC r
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

/-- **`q f`** for a rational `q` on `T_ρ` (`tfScaleOk`: the constant node, the product, the
reduce; the rounding is in the output radii). -/
theorem TFModelS.scaleQ {sw Nw : ℕ} (hW : checkWeight W sw Nw = true)
    (hpe : checkPiEnclosure pe = true) (B : JBookFacts n W jb) {ρ : ℝ} (hρ0 : 0 < ρ) {q : ℚ}
    {nA nC : ℕ → JNode α} {r rC : α} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModelS n W jb ρ d M mons nA r f)
    (hC : ∀ k < M, tfScaleOk n W pe cfg jb q (nA k) (nC k) = true)
    (hr : ble (upMul (ofRatUp |q|) r) rC = true) :
    TFModelS n W jb ρ d M mons nC rC (fun θ u => (q : ℂ) * f θ u) := by
  have hr0 := hf.rad_nonneg hρ0
  obtain ⟨φ, hA, hT⟩ := hf
  refine ⟨_, fun k hk => tfScaleOk_sound hW hpe B (hA k hk) (hC k hk),
    (hT.smul (q : ℂ)).mono_rad ?_⟩
  have hq := LawfulCertArith.ofRatUp_ge (α := α) |q|
  have hc : ‖(q : ℂ)‖ = ((|q| : ℚ) : ℝ) := by
    rw [Complex.norm_ratCast]
    push_cast
    rfl
  rw [hc]
  refine (mul_le_mul_of_nonneg_right hq hr0).trans ?_
  exact (LawfulCertArith.upMul_ge _ _ ((by positivity : (0 : ℝ) ≤ ((|q| : ℚ) : ℝ)).trans hq)
    hr0).trans (LawfulCertArith.ble_sound _ _ hr)

/-- **The bound** on `T_ρ × D(s)`. -/
theorem TFModelS.bound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {ρ : ℝ} (hρ : ρ ≤ W.rho)
    {N : ℕ → JNode α} {r : α} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModelS n W jb ρ d M mons N r f) {s η : ℚ}
    (h : tfBoundOk d M mons ((List.range M).map N) r s η = true) {θ : Fin n → ℂ}
    (hθ : θ ∈ complexStrip n ρ) {u : Fin d → ℂ} (hu : u ∈ polyDisc d s) : ‖f θ u‖ ≤ η := by
  obtain ⟨φ, hN, hT⟩ := hf
  have hat : ∀ k, k < M → nodeAt ((List.range M).map N) k = N k := by
    intro k hk
    simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_range hk]
  simp only [tfBoundOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs0, hs1⟩, hle⟩ := h
  have hs0' : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hb : CoefBd n ρ M φ (fun k => val (nodeBd (nodeAt ((List.range M).map N) k))) :=
    fun k hk θ hθ => by
      show _ ≤ val (nodeBd (nodeAt ((List.range M).map N) k))
      rw [hat k hk]
      exact JEnc.norm_le_bd (hN k hk) (strip_mono hρ hθ)
  have h1 := hT.norm_le hb hs1' hθ hu
  have hterm : ∀ k ∈ Finset.range M,
      val (nodeBd (nodeAt ((List.range M).map N) k)) * (s : ℝ) ^ monoDeg d (mons k) ≤
        val (upMul (nodeBd (nodeAt ((List.range M).map N) k))
          (ofRatUp (s ^ monoDeg d (mons k)) : α)) := by
    intro k hk
    have ha0 : 0 ≤ val (nodeBd (nodeAt ((List.range M).map N) k)) := by
      rw [hat k (Finset.mem_range.mp hk)]
      exact JEnc.bd_nonneg hW (hN k (Finset.mem_range.mp hk))
    have hq := LawfulCertArith.ofRatUp_ge (α := α) (s ^ monoDeg d (mons k))
    have hq0 : (0 : ℝ) ≤ ((s ^ monoDeg d (mons k) : ℚ) : ℝ) := by
      push_cast
      exact pow_nonneg hs0' _
    refine le_trans ?_ (LawfulCertArith.upMul_ge _ _ ha0 (hq0.trans hq))
    push_cast at hq
    exact mul_le_mul_of_nonneg_left hq ha0
  have h2 := (Finset.sum_le_sum hterm).trans (sumUp_range_ge (M := M)
    (fun k => upMul (nodeBd (nodeAt ((List.range M).map N) k))
      (ofRatUp (s ^ monoDeg d (mons k)))))
  have h3 := LawfulCertArith.upAdd_ge
    (sumUp (fun k => upMul (nodeBd (nodeAt ((List.range M).map N) k))
      (ofRatUp (s ^ monoDeg d (mons k)) : α)) (List.range M)) r
  have h4 := (LawfulCertArith.ble_sound _ _ hle).trans (LawfulCertArith.ofRatDown_le (α := α) η)
  linarith

/-- **Rescale** the slow variables by `0 ≤ s ≤ 1`: `f(θ, s v)`, the remainder unchanged. -/
theorem TFModelS.rescale {sw Nw : ℕ} (hW : checkWeight W sw Nw = true)
    (hpe : checkPiEnclosure pe = true) (B : JBookFacts n W jb) {ρ : ℝ} {s : ℚ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {N N' : ℕ → JNode α} {r : α} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModelS n W jb ρ d M mons N r f)
    (hC : ∀ k < M, tfScaleOk n W pe cfg jb (s ^ monoDeg d (mons k)) (N k) (N' k) = true) :
    TFModelS n W jb ρ d M mons N' r (fun θ v => f θ ((s : ℂ) • v)) := by
  obtain ⟨φ, hA, hT⟩ := hf
  refine ⟨fun k θ => ((s ^ monoDeg d (mons k) : ℚ) : ℂ) * φ k θ,
    fun k hk => tfScaleOk_sound hW hpe B (hA k hk) (hC k hk), fun θ hθ v hv => ?_⟩
  have hsv : (s : ℂ) • v ∈ polyDisc d 1 := fun j => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ratCast]
    have h1 := hv j
    have h2 : |(s : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by exact_mod_cast hs0)]
      exact_mod_cast hs1
    calc |(s : ℝ)| * ‖v j‖ ≤ 1 * 1 := mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have e : tfPoly M mons (fun k θ => ((s ^ monoDeg d (mons k) : ℚ) : ℂ) * φ k θ) θ v =
      tfPoly M mons φ θ ((s : ℂ) • v) := by
    unfold tfPoly
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [monoVal_smul]
    push_cast
    ring
  rw [e]
  exact hT θ hθ _ hsv

/-! ### Pins -/

/-- **Pin**: the coefficient radii move into the remainder (box nodes at `2^P`). -/
theorem TFModelS.pin {ρ : ℝ} (hρ : ρ ≤ W.rho) (hw : 0 < jb.Lb.width) {N : ℕ → JNode α} {r r' : α}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hf : TFModelS n W jb ρ d M mons N r f)
    (hN : ∀ k < M, (N k).u = false ∧ (N k).e = jb.P ∧ 2 * (N k).A < 2 ^ jb.Lb.width)
    (hr : ble (upAdd r (sumUp (fun k => (N k).r) (List.range M))) r' = true) :
    TFPin n jb ρ d M mons (fun k => (N k).x) (val r') f := by
  obtain ⟨φ, hA, hT⟩ := hf
  have hk : ∀ k < M, ∀ θ ∈ complexStrip n ρ,
      ‖φ k θ - pcFun jb.Lb n (N k).x θ / 2 ^ jb.P‖ ≤ val (N k).r := by
    intro k hkM θ hθ
    obtain ⟨hu, he, hA2⟩ := hN k hkM
    obtain ⟨F, hF, hb⟩ := hA k hkM
    have hL : jLay jb (N k).u = jb.Lb := by simp [jLay, hu]
    rw [hL] at hF
    rw [PCRep.eq_pcFun hF hw hA2] at hb
    have := (hb θ (strip_mono hρ hθ)).1
    rwa [he] at this
  intro θ hθ u hu
  have hsplit : f θ u - pinPoly n jb M mons (fun k => (N k).x) θ u =
      (f θ u - tfPoly M mons φ θ u) + ∑ k ∈ Finset.range M,
        (φ k θ - pcFun jb.Lb n (N k).x θ / 2 ^ jb.P) * monoVal (mons k) u := by
    unfold pinPoly tfPoly
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  show ‖f θ u - pinPoly n jb M mons (fun k => (N k).x) θ u‖ ≤ _
  rw [hsplit]
  have h1 := hT θ hθ u hu
  have h2 : ‖∑ k ∈ Finset.range M, (φ k θ - pcFun jb.Lb n (N k).x θ / 2 ^ jb.P) *
      monoVal (mons k) u‖ ≤ ∑ k ∈ Finset.range M, val (N k).r := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hkM => ?_)
    rw [norm_mul]
    have := hk k (Finset.mem_range.mp hkM) θ hθ
    have hm := norm_monoVal_le_one hu (mons k)
    calc _ ≤ val (N k).r * 1 := mul_le_mul this hm (norm_nonneg _) ((norm_nonneg _).trans this)
      _ = _ := mul_one _
  have h3 := sumUp_range_ge (M := M) (fun k => (N k).r)
  have h4 := LawfulCertArith.upAdd_ge r (sumUp (fun k => (N k).r) (List.range M))
  have h5 := LawfulCertArith.ble_sound _ _ hr
  calc _ ≤ ‖f θ u - tfPoly M mons φ θ u‖ + ‖∑ k ∈ Finset.range M,
        (φ k θ - pcFun jb.Lb n (N k).x θ / 2 ^ jb.P) * monoVal (mons k) u‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- A pinned candidate node encloses its packed polynomial. -/
theorem candNode_enc {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    (hw : 0 < jb.Lb.width) (hlw : 2 * 2 ^ jb.lb < 2 ^ jb.Lb.width) {x : PC} {nb : α}
    (h : candPinOk W jb x nb = true) :
    JEnc n W jb (candNode jb x nb) (fun θ => pcFun jb.Lb n x θ / 2 ^ jb.P) := by
  obtain ⟨G, hG⟩ := candPinOk_sound hW B h
  refine PEnc.congr hG fun θ hθ => ?_
  obtain ⟨F, hF, hb⟩ := hG
  simp only [candNode] at hF hb
  rw [PCRep.eq_pcFun hF hw hlw] at hb
  have h0 := (hb θ hθ).1
  rw [LawfulCertArith.val_ofInt, Int.cast_zero, norm_le_zero_iff, sub_eq_zero] at h0
  exact h0

/-- **A pinned polynomial with pinned norm bounds is a model.** -/
theorem TFPin.model {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    (hw : 0 < jb.Lb.width) (hlw : 2 * 2 ^ jb.lb < 2 ^ jb.Lb.width) {ρ : ℝ} {x : ℕ → PC}
    {nb : ℕ → α} {r : α} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hp : TFPin n jb ρ d M mons x (val r) f) (hx : ∀ k < M, candPinOk W jb (x k) (nb k) = true) :
    TFModelS n W jb ρ d M mons (fun k => candNode jb (x k) (nb k)) r f :=
  ⟨_, fun k hk => candNode_enc hW B hw hlw (hx k hk), hp⟩

/-! ### Derivatives (conditional on the remainder's derivative) -/

omit [LawfulCertArith α] in
/-- The angle derivative of the exact polynomial of a pinned model. -/
theorem dLam_pinPoly {T K j : ℕ} (hjn : j < n) {x y : ℕ → PC} {nb : ℕ → α}
    (hD : ∀ k < M, tfDThOk W jb T K j (x k) (y k) (nb k) = true) (θ : Fin n → ℂ)
    (u : Fin d → ℂ) :
    dLam ⟨j, hjn⟩ (pinPoly n jb M mons x) θ u = pinPoly n jb M mons y θ u := by
  have hA : ∀ k ∈ Finset.range M, HasDerivAt
      (fun t : ℂ => pcFun jb.Lb n (x k) (θ + Pi.single ⟨j, hjn⟩ t) / 2 ^ jb.P *
        monoVal (mons k) u)
      (2 * Real.pi * pcFun jb.Lb n (y k) θ / 2 ^ jb.P * monoVal (mons k) u) 0 := by
    intro k hk
    obtain ⟨hf, hy, -⟩ := tfDThOk_spec (hD k (Finset.mem_range.mp hk))
    rw [hy]
    exact ((hasDerivAt_pcFun_ramp hf hjn θ).div_const _).mul_const _
  have hD' := HasDerivAt.fun_sum hA
  unfold dLam dTh
  rw [show (fun t : ℂ => pinPoly n jb M mons x (θ + Pi.single ⟨j, hjn⟩ t) u) = fun t =>
    ∑ k ∈ Finset.range M, pcFun jb.Lb n (x k) (θ + Pi.single ⟨j, hjn⟩ t) / 2 ^ jb.P *
      monoVal (mons k) u from rfl, hD'.deriv]
  unfold pinPoly tfPoly
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  field_simp

omit [LawfulCertArith α] in
/-- **Conditional helper: the angle derivative of a pinned model.** The remainder's derivative is
the hypothesis `hR` (a Cauchy estimate on a narrower strip discharges it). -/
theorem TFPin.dLam_of_rem {T K j : ℕ} (hjn : j < n) {x y : ℕ → PC} {nb : ℕ → α} {ρ' r' : ℝ}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hD : ∀ k < M, tfDThOk W jb T K j (x k) (y k) (nb k) = true)
    (hR : ∀ θ ∈ complexStrip n ρ', ∀ u ∈ polyDisc d 1,
      ‖dLam ⟨j, hjn⟩ f θ u - dLam ⟨j, hjn⟩ (pinPoly n jb M mons x) θ u‖ ≤ r') :
    TFPin n jb ρ' d M mons y r' (dLam ⟨j, hjn⟩ f) := by
  intro θ hθ u hu
  have := hR θ hθ u hu
  rwa [dLam_pinPoly hjn hD θ u] at this

/-- **Conditional helper: the slow-variable derivative of a pinned model, at `s v`.** The
remainder's derivative is the hypothesis `hR` (a Cauchy estimate on `D(1) ⊃ D(s)` discharges it). -/
theorem TFPin.dU_of_rem {sw Nw : ℕ} (hW : checkWeight W sw Nw = true)
    (hpe : checkPiEnclosure pe = true) (B : JBookFacts n W jb) (hw : 0 < jb.Lb.width)
    (hlw : 2 * 2 ^ jb.lb < 2 ^ jb.Lb.width) (hM : 0 < M) {j : Fin d} {src : ℕ → Option ℕ}
    (hsh : dShiftOk d M mons j src = true) {s : ℚ} {x : ℕ → PC} {nb : ℕ → α}
    (hx : ∀ k < M, candPinOk W jb (x k) (nb k) = true) {N' : ℕ → JNode α}
    (hC : ∀ k' < M, tfScaleOk n W pe cfg jb (dShiftQ d mons j src s k')
      (candNode jb (x ((src k').getD 0)) (nb ((src k').getD 0))) (N' k') = true)
    {ρ : ℝ} {r' : α} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hR : ∀ θ ∈ complexStrip n ρ, ∀ v ∈ polyDisc d 1,
      ‖dU j f θ ((s : ℂ) • v) - dU j (pinPoly n jb M mons x) θ ((s : ℂ) • v)‖ ≤ val r') :
    TFModelS n W jb ρ d M mons N' r' (fun θ v => dU j f θ ((s : ℂ) • v)) := by
  obtain ⟨hs1, -, -⟩ := dShiftOk_spec hsh
  have hsrc : ∀ k' < M, (src k').getD 0 < M := by
    intro k' hk'
    cases hk : src k' with
    | none => simpa using hM
    | some k => simpa using (hs1 k' hk' k hk).1
  refine ⟨fun k' θ => (dShiftQ d mons j src s k' : ℂ) *
      (pcFun jb.Lb n (x ((src k').getD 0)) θ / 2 ^ jb.P), fun k' hk' => ?_, fun θ hθ v hv => ?_⟩
  · exact tfScaleOk_sound hW hpe B (candNode_enc hW B hw hlw (hx _ (hsrc k' hk'))) (hC k' hk')
  · have hd := dU_tfPoly hsh (fun k θ => pcFun jb.Lb n (x k) θ / 2 ^ jb.P) s θ v
    have e : dU j (pinPoly n jb M mons x) θ ((s : ℂ) • v) = tfPoly M mons (fun k' θ =>
        (dShiftQ d mons j src s k' : ℂ) * (pcFun jb.Lb n (x ((src k').getD 0)) θ / 2 ^ jb.P))
        θ v := by
      unfold dU
      exact hd.deriv
    have := hR θ hθ v hv
    rwa [e] at this

/-- **`(z/2^P) f`** on `T_ρ` (`tfScaleZOk`). -/
theorem TFModelS.scalez {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {ρ : ℝ} (hρ0 : 0 < ρ) {z : ℤ} {nA nC : ℕ → JNode α} {r rC : α}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hf : TFModelS n W jb ρ d M mons nA r f)
    (hC : ∀ k < M, tfScaleZOk n W jb z (nA k) (nC k) = true)
    (hr : ble (upMul (ofRatUp ((z.natAbs : ℚ) / 2 ^ jb.P)) r) rC = true) :
    TFModelS n W jb ρ d M mons nC rC (fun θ u => (z : ℂ) / 2 ^ jb.P * f θ u) := by
  have hr0 := hf.rad_nonneg hρ0
  obtain ⟨φ, hA, hT⟩ := hf
  refine ⟨_, fun k hk => tfScaleZOk_sound hW B (hA k hk) (hC k hk),
    (hT.smul ((z : ℂ) / 2 ^ jb.P)).mono_rad ?_⟩
  have hq := LawfulCertArith.ofRatUp_ge (α := α) ((z.natAbs : ℚ) / 2 ^ jb.P)
  have hc : ‖(z : ℂ) / 2 ^ jb.P‖ = (((z.natAbs : ℚ) / 2 ^ jb.P : ℚ) : ℝ) := by
    rw [norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_intCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hc]
  refine (mul_le_mul_of_nonneg_right hq hr0).trans ?_
  exact (LawfulCertArith.upMul_ge _ _ ((by rw [← hc]; exact norm_nonneg _ : (0 : ℝ) ≤ _).trans
    hq) hr0).trans (LawfulCertArith.ble_sound _ _ hr)

omit [LawfulCertArith α] in
/-- **Perturbation**: a model of `g` is a model of any `f` within `ε` of `g` on `T_ρ × D(1)`. -/
theorem TFModelS.perturb {ρ ε : ℝ} {N : ℕ → JNode α} {r r' : α}
    {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hg : TFModelS n W jb ρ d M mons N r g)
    (hfg : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1, ‖f θ u - g θ u‖ ≤ ε)
    (hr : val r + ε ≤ val r') : TFModelS n W jb ρ d M mons N r' f := by
  obtain ⟨φ, hN, hT⟩ := hg
  refine ⟨φ, hN, fun θ hθ u hu => ?_⟩
  calc ‖f θ u - tfPoly M mons φ θ u‖ = ‖(f θ u - g θ u) + (g θ u - tfPoly M mons φ θ u)‖ := by
        ring_nf
    _ ≤ ε + val r := (norm_add_le _ _).trans (add_le_add (hfg θ hθ u hu) (hT θ hθ u hu))
    _ ≤ _ := by linarith

/-- The dyadic coefficients of `∂_{u_j}` at a dyadic scale `s`: `z k' / 2^P = dShiftQ … k'`. -/
def dShiftZOk (d M : ℕ) (mons : ℕ → List ℕ) (j : ℕ) (src : ℕ → Option ℕ) (s : ℚ) (P : ℕ)
    (z : ℕ → ℤ) : Bool :=
  (List.range M).all fun k' => decide ((z k' : ℚ) / 2 ^ P = dShiftQ d mons j src s k')

/-- **Conditional helper: the slow-variable derivative of a pinned model at a dyadic scale.** As
`TFPin.dU_of_rem`, with the exact dyadic multiples `tfScaleZOk` (no rounding of the factor). -/
theorem TFPin.dU_of_remZ {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    (hw : 0 < jb.Lb.width) (hlw : 2 * 2 ^ jb.lb < 2 ^ jb.Lb.width) (hM : 0 < M) {j : Fin d}
    {src : ℕ → Option ℕ} (hsh : dShiftOk d M mons j src = true) {s : ℚ} {z : ℕ → ℤ}
    (hz : dShiftZOk d M mons j src s jb.P z = true) {x : ℕ → PC} {nb : ℕ → α}
    (hx : ∀ k < M, candPinOk W jb (x k) (nb k) = true) {N' : ℕ → JNode α}
    (hC : ∀ k' < M, tfScaleZOk n W jb (z k')
      (candNode jb (x ((src k').getD 0)) (nb ((src k').getD 0))) (N' k') = true)
    {ρ : ℝ} {r' : α} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hR : ∀ θ ∈ complexStrip n ρ, ∀ v ∈ polyDisc d 1,
      ‖dU j f θ ((s : ℂ) • v) - dU j (pinPoly n jb M mons x) θ ((s : ℂ) • v)‖ ≤ val r') :
    TFModelS n W jb ρ d M mons N' r' (fun θ v => dU j f θ ((s : ℂ) • v)) := by
  obtain ⟨hs1, -, -⟩ := dShiftOk_spec hsh
  simp only [dShiftZOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hz
  have hsrc : ∀ k' < M, (src k').getD 0 < M := by
    intro k' hk'
    cases hk : src k' with
    | none => simpa using hM
    | some k => simpa using (hs1 k' hk' k hk).1
  refine ⟨fun k' θ => (dShiftQ d mons j src s k' : ℂ) *
      (pcFun jb.Lb n (x ((src k').getD 0)) θ / 2 ^ jb.P), fun k' hk' => ?_, fun θ hθ v hv => ?_⟩
  · have := tfScaleZOk_sound hW B (candNode_enc hW B hw hlw (hx _ (hsrc k' hk'))) (hC k' hk')
    refine PEnc.congr this fun θ _ => ?_
    have hq : ((z k' : ℂ) / 2 ^ jb.P) = ((dShiftQ d mons j src s k' : ℚ) : ℂ) := by
      rw [← hz k' hk']
      push_cast
      rfl
    simp only [hq]
  · have hd := dU_tfPoly hsh (fun k θ => pcFun jb.Lb n (x k) θ / 2 ^ jb.P) s θ v
    have e : dU j (pinPoly n jb M mons x) θ ((s : ℂ) • v) = tfPoly M mons (fun k' θ =>
        (dShiftQ d mons j src s k' : ℂ) * (pcFun jb.Lb n (x ((src k').getD 0)) θ / 2 ^ jb.P))
        θ v := by
      unfold dU
      exact hd.deriv
    have := hR θ hθ v hv
    rwa [e] at this

end Sound

end KAM.CertificateSharp.PackedTF
