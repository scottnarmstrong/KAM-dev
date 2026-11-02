/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.RampM
public import KAM.CertificateSharp.PackedTF.Assembly

/-!
# Derivatives of Taylor × Fourier polynomials (the order-2 identity terms, HD11964-P2B)

The order-2 identity terms (`chartRate_approxIntegral₂`) are brackets and angle derivatives of the
generators and the perturbation. On a Taylor × Fourier polynomial with exact packed coefficients
both derivatives are exact operations on the packed data:

* the angle derivative `∂_{λ_j} = (2π)⁻¹ ∂_{θ_j}` multiplies the mode `k` by `i k_j`: the
  closed-form ramp of `RampM.lean` and a quarter turn (`pcI`);
* the slow-variable derivative `∂_{u_j}` shifts the Taylor coefficients (`dShiftOk`, a decided
  re-indexing table) with the integer factors `m_j + 1`.

Both derivatives are complex line derivatives (`dTh`, `dLam`, `dU`), the form a one-variable
Cauchy estimate applies to. The polynomial parts are differentiated here; the remainders of the
models are the consumer's (Cauchy bounds, kamx-hd11964), see `ModelS.lean`.

* `pcFun`: the function of a packed complex value (its slots read back); `PCRep.eq_pcFun`;
* `hasDerivAt_pcFun_ramp`: `∂_{λ_j}` of a packed value is the packed value `pcI (pcRampM …)`;
* `tfDThOk`, `tfDThOk_spec`: the angle-derivative block of one pinned coefficient;
* `hasDerivAt_monoVal`, `dShiftOk`, `dU_tfPoly`: the slow-variable derivative, rescaled by `s`.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

/-! ### The function of a packed value -/

/-- The function of a packed complex value on a layout: its slots read back. -/
def pcFun (L : PackLayout) (n : ℕ) (x : PC) (θ : Fin n → ℂ) : ℂ :=
  slotSum L n (unpackSlots L.width L.denseLen x.re) θ +
    Complex.I * slotSum L n (unpackSlots L.width L.denseLen x.im) θ

/-- The quarter turn `i x` of a packed complex value. -/
def pcI (x : PC) : PC := ⟨-x.im, x.re⟩

theorem SRep_unpack {L : PackLayout} {A : ℕ} {Z : ℤ} {d : List ℤ} (h : SRep L A Z d)
    (hw : 0 < L.width) (hA : 2 * A < 2 ^ L.width) : unpackSlots L.width L.denseLen Z = d := by
  have hsb : SlotsBounded L.width d := fun c hc => by
    have h1 := h.bound c hc
    have h2 : (2 : ℤ) * |c| ≤ 2 * A := by linarith
    exact lt_of_le_of_lt h2 (by exact_mod_cast hA)
  rw [← h.pack, ← h.len]
  exact unpackSlots_packSum hw hsb

/-- A packed representation is the read-back function. -/
theorem PCRep.eq_pcFun {L : PackLayout} {A n : ℕ} {x : PC} {F : (Fin n → ℂ) → ℂ}
    (h : PCRep L A x n F) (hw : 0 < L.width) (hA : 2 * A < 2 ^ L.width) : F = pcFun L n x := by
  obtain ⟨dr, di, hr, hi, hF⟩ := h
  funext θ
  rw [hF θ, pcFun, SRep_unpack hr hw hA, SRep_unpack hi hw hA]

/-! ### Line derivatives -/

variable {n d : ℕ}

/-- The derivative in `θ_j` (complex line derivative). -/
def dTh (j : Fin n) (F : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) (θ : Fin n → ℂ) (u : Fin d → ℂ) : ℂ :=
  deriv (fun t : ℂ => F (θ + Pi.single j t) u) 0

/-- The angle derivative `∂_{λ_j} = (2π)⁻¹ ∂_{θ_j}` (`λ = 2π θ`). -/
def dLam (j : Fin n) (F : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) (θ : Fin n → ℂ) (u : Fin d → ℂ) : ℂ :=
  dTh j F θ u / (2 * Real.pi)

/-- The derivative in the slow variable `u_j` (complex line derivative). -/
def dU (j : Fin d) (F : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) (θ : Fin n → ℂ) (u : Fin d → ℂ) : ℂ :=
  deriv (fun t : ℂ => F θ (u + Pi.single j t)) 0

theorem character_add_single (k : Fin n → ℤ) (θ : Fin n → ℂ) (j : Fin n) (t : ℂ) :
    character k (θ + Pi.single j t) =
      character k θ * Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) * t) := by
  unfold character
  rw [← Complex.exp_add]
  congr 1
  have hs : ∑ l, (k l : ℂ) * (θ + Pi.single j t : Fin n → ℂ) l =
      ∑ l, (k l : ℂ) * θ l + (k j : ℂ) * t := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [hs]
  ring

theorem hasDerivAt_character_line (k : Fin n → ℤ) (θ : Fin n → ℂ) (j : Fin n) :
    HasDerivAt (fun t : ℂ => character k (θ + Pi.single j t))
      (character k θ * (2 * Real.pi * Complex.I * (k j : ℂ))) 0 := by
  have h := (((hasDerivAt_id (0 : ℂ)).const_mul
    (2 * Real.pi * Complex.I * (k j : ℂ))).cexp).const_mul (character k θ)
  simp only [id, mul_zero, Complex.exp_zero, mul_one, one_mul] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [character_add_single]

/-- `∂_{θ_j}` of a slot sum: `2πi` times the slot sum of the ramp along `j`. -/
theorem hasDerivAt_slotSum (L : PackLayout) (dd : List ℤ) (θ : Fin n → ℂ) (j : Fin n) :
    HasDerivAt (fun t : ℂ => slotSum L n dd (θ + Pi.single j t))
      (2 * Real.pi * Complex.I * slotSum L n (rampSlots L j dd) θ) 0 := by
  have hA : ∀ i ∈ Finset.range dd.length, HasDerivAt
      (fun t : ℂ => (dd.getD i 0 : ℂ) * character (certKeyFun n (keyOf L i)) (θ + Pi.single j t))
      ((dd.getD i 0 : ℂ) * (character (certKeyFun n (keyOf L i)) θ *
        (2 * Real.pi * Complex.I * (certKeyFun n (keyOf L i) j : ℂ)))) 0 :=
    fun i _ => (hasDerivAt_character_line (certKeyFun n (keyOf L i)) θ j).const_mul _
  have h := HasDerivAt.fun_sum hA
  have hv : ∑ i ∈ Finset.range dd.length, (dd.getD i 0 : ℂ) *
      (character (certKeyFun n (keyOf L i)) θ *
        (2 * Real.pi * Complex.I * (certKeyFun n (keyOf L i) j : ℂ))) =
      2 * Real.pi * Complex.I * slotSum L n (rampSlots L j dd) θ := by
    rw [slotSum_rampSlots, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [certKeyFun]
    push_cast
    ring
  rw [hv] at h
  exact h

/-! ### The angle derivative of a packed value -/

/-- The facts the ramp needs (decided once per node and layout). -/
def rampFactsOk (L : PackLayout) (l T K : ℕ) (j : ℕ) (x : PC) : Bool :=
  layoutWf L && rampMOk L T && rampBoundOk L j K && decide (j < 2) && decide (0 < K) &&
    decide (0 < L.width) && decide (2 * (K * 2 ^ l) < 2 ^ L.width) && boxOk L l x.re &&
    boxOk L l x.im

theorem SRep_of_boxOk {L : PackLayout} {l : ℕ} {Z : ℤ} (h : boxOk L l Z = true) :
    ∃ dd : List ℤ, SRep L (2 ^ l) Z dd := boxOk_sound h

/-- **`∂_{λ_j}` of a packed value** is the packed value `pcI (pcRampM L j T x)`. -/
theorem hasDerivAt_pcFun_ramp {L : PackLayout} {l T K j : ℕ} {x : PC}
    (h : rampFactsOk L l T K j x = true) (hjn : j < n) (θ : Fin n → ℂ) :
    HasDerivAt (fun t : ℂ => pcFun L n x (θ + Pi.single ⟨j, hjn⟩ t))
      (2 * Real.pi * pcFun L n (pcI (pcRampM L j T x)) θ) 0 := by
  simp only [rampFactsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwf, hM⟩, hK⟩, hj⟩, hK0⟩, hw⟩, hKl⟩, hre⟩, him⟩ := h
  obtain ⟨dr, hr⟩ := boxOk_sound hre
  obtain ⟨di, hi⟩ := boxOk_sound him
  have hl : 2 * 2 ^ l < 2 ^ L.width :=
    calc 2 * 2 ^ l = 2 * (1 * 2 ^ l) := by ring
      _ ≤ 2 * (K * 2 ^ l) := by gcongr; omega
      _ < _ := hKl
  have hKr := SRep_rampM hr hw hl hj hwf hM hK
  have hKi := SRep_rampM hi hw hl hj hwf hM hK
  have hneg := (SRep.neg hKi).1
  have hx : pcFun L n x = fun θ => slotSum L n dr θ + Complex.I * slotSum L n di θ := by
    funext θ
    rw [pcFun, SRep_unpack hr hw hl, SRep_unpack hi hw hl]
  have hy : pcFun L n (pcI (pcRampM L j T x)) = fun θ =>
      -slotSum L n (rampSlots L j di) θ + Complex.I * slotSum L n (rampSlots L j dr) θ := by
    funext θ
    simp only [pcFun, pcI, pcRampM]
    rw [SRep_unpack hneg hw hKl, SRep_unpack hKr hw hKl, (SRep.neg hKi).2]
  rw [hx, hy]
  have h1 := hasDerivAt_slotSum L dr θ ⟨j, hjn⟩
  have h2 := (hasDerivAt_slotSum L di θ ⟨j, hjn⟩).const_mul Complex.I
  convert h1.add h2 using 1
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The angle-derivative block** of one pinned coefficient: the named output `y` is
`i ∂ₖ`-ramp of the input `x` along the axis `j`, and both are pinned (`candPinOk`). -/
def tfDThOk (W : CertWeight) (jb : JBook) {α : Type} [CertArith α] (T K j : ℕ) (x y : PC)
    (nb : α) : Bool :=
  rampFactsOk jb.Lb jb.lb T K j x && y.re == -rampZM jb.Lb j T x.im &&
    y.im == rampZM jb.Lb j T x.re && candPinOk W jb y nb

theorem tfDThOk_spec {W : CertWeight} {jb : JBook} {α : Type} [CertArith α] {T K j : ℕ}
    {x y : PC} {nb : α} (h : tfDThOk W jb T K j x y nb = true) :
    rampFactsOk jb.Lb jb.lb T K j x = true ∧ y = pcI (pcRampM jb.Lb j T x) ∧
      candPinOk W jb y nb = true := by
  simp only [tfDThOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, ?_, h4⟩
  cases y
  simp only [pcI, pcRampM] at h2 h3 ⊢
  rw [h2, h3]

/-! ### The slow-variable derivative of a monomial -/

theorem monoVal_add_single (m : List ℕ) (u : Fin d → ℂ) (j : Fin d) (t : ℂ) :
    monoVal m (u + Pi.single j t) =
      (∏ l ∈ Finset.univ.erase j, u l ^ m.getD l 0) * (u j + t) ^ m.getD j 0 := by
  unfold monoVal
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  · refine Finset.prod_congr rfl fun l hl => ?_
    simp [Finset.ne_of_mem_erase hl]
  · simp

/-- `∂_{u_j}` of a monomial along the line. -/
theorem hasDerivAt_monoVal (m : List ℕ) (u : Fin d → ℂ) (j : Fin d) :
    HasDerivAt (fun t : ℂ => monoVal m (u + Pi.single j t))
      ((∏ l ∈ Finset.univ.erase j, u l ^ m.getD l 0) *
        ((m.getD j 0 : ℂ) * u j ^ (m.getD j 0 - 1))) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).const_add (u j)).pow (m.getD j 0)
  simp only [id, add_zero, mul_one] at h
  refine (h.const_mul (∏ l ∈ Finset.univ.erase j, u l ^ m.getD l 0)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.pow_apply]
  rw [monoVal_add_single]

/-- The monomial `m + e_j` (on the first `d` exponents) of `m'`: decided entrywise. -/
def monoSuccOk (d : ℕ) (j : ℕ) (m m' : List ℕ) : Bool :=
  (List.range d).all fun l => m.getD l 0 == m'.getD l 0 + if l = j then 1 else 0

theorem monoSuccOk_spec {j : Fin d} {m m' : List ℕ} (h : monoSuccOk d j m m' = true) (l : Fin d) :
    m.getD l 0 = m'.getD l 0 + if l = j then 1 else 0 := by
  simp only [monoSuccOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h l l.isLt
  rw [this]
  congr 1
  simp [Fin.ext_iff]

/-- With `m = m' + e_j`: `∂_{u_j} u^m = (m'_j + 1) u^{m'}`. -/
theorem dmono_eq {j : Fin d} {m m' : List ℕ} (h : monoSuccOk d j m m' = true) (u : Fin d → ℂ) :
    (∏ l ∈ Finset.univ.erase j, u l ^ m.getD l 0) * ((m.getD j 0 : ℂ) * u j ^ (m.getD j 0 - 1)) =
      ((m'.getD j 0 + 1 : ℕ) : ℂ) * monoVal m' u := by
  have hj := monoSuccOk_spec h j
  simp only [↓reduceIte] at hj
  unfold monoVal
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hj, Nat.add_sub_cancel]
  have hp : ∏ l ∈ Finset.univ.erase j, u l ^ m.getD l 0 =
      ∏ l ∈ Finset.univ.erase j, u l ^ m'.getD l 0 := by
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [monoSuccOk_spec h l]
    simp [Finset.ne_of_mem_erase hl]
  rw [hp]
  ring

/-- With `m_j = 0` the derivative vanishes. -/
theorem dmono_zero {j : Fin d} {m : List ℕ} (h : m.getD j 0 = 0) (u : Fin d → ℂ) :
    (∏ l ∈ Finset.univ.erase j, u l ^ m.getD l 0) * ((m.getD j 0 : ℂ) * u j ^ (m.getD j 0 - 1)) =
      0 := by
  rw [h]
  simp

theorem monoVal_smul (m : List ℕ) (s : ℂ) (v : Fin d → ℂ) :
    monoVal m (s • v) = s ^ monoDeg d m * monoVal m v := by
  unfold monoVal monoDeg
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-! ### The re-indexing table of `∂_{u_j}` -/

/-- **The table of `∂_{u_j}`**: `src k' = some k` exactly when `mons k = mons k' + e_j`, every `k`
with `(mons k)_j > 0` is the source of some `k'`, and no two `k'` share a source. -/
def dShiftOk (d M : ℕ) (mons : ℕ → List ℕ) (j : ℕ) (src : ℕ → Option ℕ) : Bool :=
  (List.range M).all (fun k' => match src k' with
    | some k => decide (k < M) && monoSuccOk d j (mons k) (mons k')
    | none => true) &&
  (List.range M).all (fun k => (mons k).getD j 0 == 0 ||
    (List.range M).any fun k' => src k' == some k) &&
  (List.range M).all fun a => (List.range M).all fun b =>
    !(src a == src b && (src a).isSome) || a == b

theorem dShiftOk_spec {M : ℕ} {mons : ℕ → List ℕ} {j : Fin d} {src : ℕ → Option ℕ}
    (h : dShiftOk d M mons j src = true) :
    (∀ k' < M, ∀ k, src k' = some k → k < M ∧ monoSuccOk d j (mons k) (mons k') = true) ∧
      (∀ k < M, (mons k).getD j 0 ≠ 0 → ∃ k' < M, src k' = some k) ∧
      (∀ a < M, ∀ b < M, ∀ k, src a = some k → src b = some k → a = b) := by
  simp only [dShiftOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun k' hk' k hk => ?_, fun k hk hne => ?_, fun a ha b hb k hka hkb => ?_⟩
  · have := h1 k' hk'
    rw [hk] at this
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  · have := h2 k hk
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, List.any_eq_true, List.mem_range]
      at this
    obtain ⟨k', hk', he⟩ := this
    exact ⟨k', hk', by simpa using he⟩
  · have := h3 a ha b hb
    simp only [hka, hkb, beq_self_eq_true, Option.isSome_some, Bool.and_self, Bool.not_true,
      Bool.false_or, beq_iff_eq] at this
    exact this

/-- The coefficient of `∂_{u_j}` at the scale `s` (`0` without a source). -/
def dShiftQ (d : ℕ) (mons : ℕ → List ℕ) (j : ℕ) (src : ℕ → Option ℕ) (s : ℚ) (k' : ℕ) : ℚ :=
  if (src k').isSome then ((mons k').getD j 0 + 1 : ℕ) * s ^ monoDeg d (mons k') else 0

/-- One term of `∂_{u_j}` of a Taylor × Fourier polynomial at `s v`, before re-indexing. -/
def dTerm (mons : ℕ → List ℕ) (j : Fin d) (φ : ℕ → (Fin n → ℂ) → ℂ) (s : ℚ) (θ : Fin n → ℂ)
    (v : Fin d → ℂ) (k : ℕ) : ℂ :=
  φ k θ * ((∏ l ∈ Finset.univ.erase j, ((s : ℂ) • v) l ^ (mons k).getD l 0) *
    (((mons k).getD j 0 : ℂ) * ((s : ℂ) • v) j ^ ((mons k).getD j 0 - 1)))

/-- The re-indexing of the derivative's terms by the table. -/
theorem dU_tfPoly_val {M : ℕ} {mons : ℕ → List ℕ} {j : Fin d} {src : ℕ → Option ℕ}
    (h : dShiftOk d M mons j src = true) (φ : ℕ → (Fin n → ℂ) → ℂ) (s : ℚ) (θ : Fin n → ℂ)
    (v : Fin d → ℂ) :
    ∑ k ∈ Finset.range M, dTerm mons j φ s θ v k =
      tfPoly M mons (fun k' θ => (dShiftQ d mons j src s k' : ℂ) * φ ((src k').getD 0) θ) θ v := by
  obtain ⟨hs1, hs2, hs3⟩ := dShiftOk_spec h
  have hterm : ∀ k' ∈ Finset.range M,
      (dShiftQ d mons j src s k' : ℂ) * φ ((src k').getD 0) θ * monoVal (mons k') v =
        if (src k').isSome then dTerm mons j φ s θ v ((src k').getD 0) else 0 := by
    intro k' hk'
    unfold dShiftQ
    cases hsk : src k' with
    | none => simp
    | some k =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, dTerm]
      have hok := (hs1 k' (Finset.mem_range.mp hk') k hsk).2
      rw [dmono_eq hok, monoVal_smul]
      push_cast
      ring
  have hinj : Set.InjOn (fun k' => (src k').getD 0)
      ((Finset.range M).filter fun k' => (src k').isSome) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    obtain ⟨ka, hka⟩ := Option.isSome_iff_exists.mp ha.2
    obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp hb.2
    simp only [hka, hkb, Option.getD_some] at hab
    subst hab
    exact hs3 a ha.1 b hb.1 ka hka hkb
  have himg : ((Finset.range M).filter fun k' => (src k').isSome).image
      (fun k' => (src k').getD 0) = (Finset.range M).filter fun k => (mons k).getD j 0 ≠ 0 := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨k', ⟨hk', hsome⟩, rfl⟩
      obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hsome
      have h1 := hs1 k' hk' k0 hk0
      rw [hk0, Option.getD_some]
      refine ⟨h1.1, ?_⟩
      have h2 := monoSuccOk_spec h1.2 j
      simp only [↓reduceIte] at h2
      omega
    · rintro ⟨hk, hne⟩
      obtain ⟨k', hk', hsk⟩ := hs2 k hk hne
      exact ⟨k', ⟨hk', by simp [hsk]⟩, by simp [hsk]⟩
  have hR : tfPoly M mons (fun k' θ => (dShiftQ d mons j src s k' : ℂ) * φ ((src k').getD 0) θ)
      θ v = ∑ k ∈ (Finset.range M).filter (fun k => (mons k).getD j 0 ≠ 0),
        dTerm mons j φ s θ v k := by
    unfold tfPoly
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← himg, Finset.sum_image hinj]
  rw [hR, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hne
  · rfl
  · push Not at hne
    unfold dTerm
    rw [dmono_zero hne, mul_zero]

/-- **`∂_{u_j}` of a Taylor × Fourier polynomial at `s v`**: the re-indexed coefficients times
`(m'_j + 1) s^{|m'|}`. -/
theorem dU_tfPoly {M : ℕ} {mons : ℕ → List ℕ} {j : Fin d} {src : ℕ → Option ℕ}
    (h : dShiftOk d M mons j src = true) (φ : ℕ → (Fin n → ℂ) → ℂ) (s : ℚ) (θ : Fin n → ℂ)
    (v : Fin d → ℂ) :
    HasDerivAt (fun t : ℂ => tfPoly M mons φ θ ((s : ℂ) • v + Pi.single j t))
      (tfPoly M mons (fun k' θ => (dShiftQ d mons j src s k' : ℂ) * φ ((src k').getD 0) θ) θ v)
      0 := by
  have hA : ∀ k ∈ Finset.range M, HasDerivAt
      (fun t : ℂ => φ k θ * monoVal (mons k) ((s : ℂ) • v + Pi.single j t))
      (dTerm mons j φ s θ v k) 0 :=
    fun k _ => (hasDerivAt_monoVal (mons k) ((s : ℂ) • v) j).const_mul (φ k θ)
  have hD := HasDerivAt.fun_sum hA
  rw [dU_tfPoly_val h] at hD
  exact hD

end KAM.CertificateSharp.PackedTF
