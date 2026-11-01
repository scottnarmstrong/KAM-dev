/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.Packed.JetLeaf

/-!
# The rounding leaf: landed models packed at a scale below the arithmetic's

`jLeaf` reads a leaf's mantissas at the book's scale `2^jb.P`, so the book's scale must equal the
precision of the landed arithmetic (`CertFixed.toMant P` decodes only at `P`). `jLeafR` keeps the
landed arithmetic (`CertFixed 128`, the landed embedding) and reads the mantissas at its own scale
`2^jLeafP0` (`jLeafP0 = 128`), then floor-divides them by `2^(jLeafP0 - jb.P)`. The remainders, at
their weighted size `Σ |r_k| w^{|k|₁} / 2^jLeafP0` (in `ℚ`, rounded up), go into the radius.
At `jb.P = jLeafP0` nothing is rounded and the radius gains `ofRatUp 0`.

`jLeafR` has the signature of `jLeaf` and `jLeafR_sound` that of `jLeaf_sound`, so a block checker
written with `jLeaf` becomes one with the rounding leaf by renaming (`Packed/R/`, V2-PACKED-P64).
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.Packed

open KAM KAM.Certificate KAM.Certificate.CertArith

/-- The scale at which `jLeafR` reads a landed model's mantissas: the precision of the landed
arithmetic `CertFixed 128`. -/
def jLeafP0 : ℕ := 128

/-- Integer Fourier data with each coefficient floor-divided by `2^s`. -/
def roundQ (s : ℕ) (xs : List (CertKey × ℤ)) : List (CertKey × ℤ) :=
  xs.map fun t => (t.1, t.2 / 2 ^ s)

/-- The remainders of `roundQ`. -/
def roundR (s : ℕ) (xs : List (CertKey × ℤ)) : List (CertKey × ℤ) :=
  xs.map fun t => (t.1, t.2 % 2 ^ s)

/-- The weighted size `Σ |c_k| w^{|k|₁}` of integer Fourier data, in `ℚ`. -/
def intWeightQ (W : CertWeight) (xs : List (CertKey × ℤ)) : ℚ :=
  (xs.map fun t => (t.2.natAbs : ℚ) * W.w ^ keyDeg t.1).sum

section Defs

variable {α : Type} [CertArith α] (W : CertWeight) (pe : PiEnclosure α) (cfg : ModelConfig α)
  (jb : JBook)

/-- **The rounding leaf node** of a landed model, on `LU0` (`u`) or on the box, at the scale
`2^jb.P`: the mantissas at `2^jLeafP0`, floor-divided by `2^(jLeafP0 - jb.P)`, the remainders in
the radius. -/
def jLeafR (u : Bool) (A : ℕ) (m : CertModel α) : Option (JNode α) :=
  match (jBoxTrunc W (jLay jb u) (CertModel.toDeg W pe 0 m)).poly.toMants cfg.toMant
      jLeafP0 with
  | some (re, im) =>
    if decide (jb.P ≤ jLeafP0) &&
        (if u then decide (A ≤ jb.aC) else decide (A ≤ 2 ^ jb.lb)) &&
        packRepOk (jLay jb u) (roundQ (jLeafP0 - jb.P) re) A &&
        packRepOk (jLay jb u) (roundQ (jLeafP0 - jb.P) im) A then
      some ⟨u, A, jb.P, ⟨packOf (jLay jb u) (roundQ (jLeafP0 - jb.P) re),
          packOf (jLay jb u) (roundQ (jLeafP0 - jb.P) im)⟩,
        upAdd (jBoxTrunc W (jLay jb u) (CertModel.toDeg W pe 0 m)).rad
          (ofRatUp ((intWeightQ W (roundR (jLeafP0 - jb.P) re) +
            intWeightQ W (roundR (jLeafP0 - jb.P) im)) / 2 ^ jLeafP0)),
        pnorm W jb.q (if u then jb.lc else jb.ln) (jLay jb u) jb.P
          ⟨packOf (jLay jb u) (roundQ (jLeafP0 - jb.P) re),
            packOf (jLay jb u) (roundQ (jLeafP0 - jb.P) im)⟩⟩
    else none
  | none => none

end Defs

section Sound

/-- Floor division and remainder split the integer data exactly. -/
theorem intEval_round (n s : ℕ) (xs : List (CertKey × ℤ)) (θ : Fin n → ℂ) :
    intEval n xs θ = 2 ^ s * intEval n (roundQ s xs) θ + intEval n (roundR s xs) θ := by
  induction xs with
  | nil => simp [roundQ, roundR, intEval_nil]
  | cons t ts ih =>
    simp only [roundQ, roundR, List.map_cons] at ih ⊢
    rw [intEval_cons, intEval_cons, intEval_cons, ih]
    have hz : ((t.2 : ℤ) : ℂ) = 2 ^ s * ((t.2 / 2 ^ s : ℤ) : ℂ) + ((t.2 % 2 ^ s : ℤ) : ℂ) := by
      have := Int.mul_ediv_add_emod t.2 (2 ^ s)
      exact_mod_cast this.symm
    rw [hz]
    ring

/-- The weighted size bounds integer data on the strip. -/
theorem norm_intEval_le_intWeightQ {n : ℕ} {W : CertWeight} {s N : ℕ}
    (hW : checkWeight W s N = true) (xs : List (CertKey × ℤ)) {θ : Fin n → ℂ}
    (hθ : θ ∈ complexStrip n W.rho) :
    ‖intEval n xs θ‖ ≤ ((intWeightQ W xs : ℚ) : ℝ) := by
  induction xs with
  | nil => simp [intEval_nil, intWeightQ]
  | cons t ts ih =>
    rw [intEval_cons]
    have ht : ‖(t.2 : ℂ) * character (certKeyFun n t.1) θ‖ ≤
        (t.2.natAbs : ℝ) * (W.w : ℝ) ^ keyDeg t.1 := by
      rw [norm_mul, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (norm_character_le_keyDeg hW t.1 hθ) (abs_nonneg _)
    have hq : ((intWeightQ W (t :: ts) : ℚ) : ℝ) =
        (t.2.natAbs : ℝ) * (W.w : ℝ) ^ keyDeg t.1 + ((intWeightQ W ts : ℚ) : ℝ) := by
      simp only [intWeightQ, List.map_cons, List.sum_cons]
      push_cast
      ring
    rw [hq]
    exact (norm_add_le _ _).trans (add_le_add ht ih)

variable {α : Type} [CertArith α] [LawfulCertArith α] {n : ℕ} {W : CertWeight}
  {pe : PiEnclosure α} {cfg : ModelConfig α} {jb : JBook}

/-- **A rounding leaf node encloses the function of its landed model.** -/
theorem jLeafR_sound {s N : ℕ} (hW : checkWeight W s N = true) (hpe : checkPiEnclosure pe = true)
    (B : JBookFacts n W jb) {u : Bool} {A : ℕ} {m : CertModel α} {f : (Fin n → ℂ) → ℂ}
    (hm : m.Encloses n W.rho f) {nd : JNode α} (h : jLeafR W pe cfg jb u A m = some nd) :
    JEnc n W jb nd f := by
  have h1 := jBoxTrunc_encloses hW (jLay jb u) (hm.toDeg hW hpe 0)
  have hd : (jBoxTrunc W (jLay jb u) (CertModel.toDeg W pe 0 m)).deg = 0 := by
    simp [jBoxTrunc, toDeg_deg]
  unfold jLeafR at h
  generalize hT : (jBoxTrunc W (jLay jb u) (CertModel.toDeg W pe 0 m)).poly.toMants cfg.toMant
    jLeafP0 = T at h
  rcases T with _ | ⟨re, im⟩
  · cases h
  · simp only at h
    by_cases hc : (decide (jb.P ≤ jLeafP0) &&
        (if u then decide (A ≤ jb.aC) else decide (A ≤ 2 ^ jb.lb)) &&
        packRepOk (jLay jb u) (roundQ (jLeafP0 - jb.P) re) A &&
        packRepOk (jLay jb u) (roundQ (jLeafP0 - jb.P) im) A) = true
    · simp only [hc, ↓reduceIte] at h
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hP, hA⟩, hpr⟩, hpi⟩ := hc
      simp only [decide_eq_true_eq] at hP
      have hw : layoutWf (jLay jb u) = true := by cases u <;> simp [jLay, B.wb, B.w0]
      have hok : normOk W jb.q (if u then jb.lc else jb.ln) A (jLay jb u) = true := by
        cases u
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hA ⊢
          exact normOk_mono B.nN hA
        · simp only [↓reduceIte, decide_eq_true_eq] at hA ⊢
          exact normOk_mono B.nC hA
      set sc := jLeafP0 - jb.P with hsc
      set Qr := roundQ sc re
      set Qi := roundQ sc im
      obtain ⟨d1, s1, e1⟩ := srep_of_packRepOk hw hpr
      obtain ⟨d2, s2, e2⟩ := srep_of_packRepOk hw hpi
      have hx : PCRep (jLay jb u) A ⟨packOf (jLay jb u) Qr, packOf (jLay jb u) Qi⟩ n
          (fun θ => (intEval n Qr θ + Complex.I * intEval n Qi θ) / 2 ^ jb.P * 2 ^ jb.P) := by
        refine ⟨d1, d2, s1, s2, fun θ => ?_⟩
        beta_reduce
        rw [← e1 n θ, ← e2 n θ]
        field_simp
      refine PEnc.ofPCRep hW hok hx fun θ hθ => ?_
      have hTe := CertPoly.toMants_sound hT θ
      have hre := intEval_round n sc re θ
      have him := intEval_round n sc im θ
      have hP0 : (2 : ℂ) ^ jLeafP0 = 2 ^ sc * 2 ^ jb.P := by
        rw [← pow_add]
        congr 1
        omega
      set E := (jBoxTrunc W (jLay jb u) (CertModel.toDeg W pe 0 m)).poly.eval n θ
      set Rr := intEval n (roundR sc re) θ
      set Ri := intEval n (roundR sc im) θ
      have hsplit : f θ - (intEval n Qr θ + Complex.I * intEval n Qi θ) / 2 ^ jb.P =
          (f θ - E) + (Rr + Complex.I * Ri) / 2 ^ jLeafP0 := by
        have hE : E = (intEval n Qr θ + Complex.I * intEval n Qi θ) / 2 ^ jb.P +
            (Rr + Complex.I * Ri) / 2 ^ jLeafP0 := by
          rw [show E = _ from hTe, hre, him, hP0]
          field_simp
          ring
        rw [hE]
        ring
      have hR : ‖(Rr + Complex.I * Ri) / 2 ^ jLeafP0‖ ≤
          (((intWeightQ W (roundR sc re) + intWeightQ W (roundR sc im)) / 2 ^ jLeafP0 : ℚ) :
            ℝ) := by
        rw [norm_div, norm_pow, Complex.norm_ofNat]
        have h2 : (0 : ℝ) < 2 ^ jLeafP0 := by positivity
        rw [div_le_iff₀ h2]
        push_cast
        rw [div_mul_cancel₀ _ h2.ne']
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact norm_intEval_le_intWeightQ hW _ hθ
        · rw [norm_mul, Complex.norm_I, one_mul]
          exact norm_intEval_le_intWeightQ hW _ hθ
      have hT1 := encloses_deg0 h1 hd hθ
      have hu := LawfulCertArith.upAdd_ge
        (jBoxTrunc W (jLay jb u) (CertModel.toDeg W pe 0 m)).rad
        (ofRatUp ((intWeightQ W (roundR sc re) + intWeightQ W (roundR sc im)) / 2 ^ jLeafP0) :
          α)
      have hq := LawfulCertArith.ofRatUp_ge (α := α)
        ((intWeightQ W (roundR sc re) + intWeightQ W (roundR sc im)) / 2 ^ jLeafP0)
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      linarith
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h

end Sound

end KAM.CertificateSharp.Packed
