/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Check.RealFourier
public import LG00.Confinement.Facts
public import KAM.Application.GraphCheck

/-!
# LG00-CONF: the per-torus checks (TF2, TF4–TF6, TR1)

`Bool` checks on a certificate's own data, with their soundness, parametric in the certificate
(no data). They read the emitted embedding `c.K` on **real** angles only (`RealFourier`):

* `checkEnergyLevel c`: `E₀ = (κ/ℓ) H₁₁(Table 3)` (TF2);
* `checkAngleRowsReal c λ`: `0 ≤ λ`, `λ ρ∞ + disp < ρ∞`, and each angle row
  `(2π)^{d} 2π Σ 2|c| |k|₁ ≤ λ` (TF4 in its real-torus form, and TR1);
* `checkActRow c Λ`: the same bound for the action row `a₁` (TF5);
* `checkAngleSup c Ū`: each angle displacement `(2π)^{d} (|a₀| + Σ 2|c|) ≤ Ū` (TF6);
* `torusFacts_of_checks`: `TorusFacts c` from these, `checkStatic`, `checkHamBounds` and the
  Hamiltonian identity `IsLG00Ham c.H` (TF1, conjunct 1 of the certified-torus statement).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM KAM.Certificate KAM.Application CertArith

variable {α : Type} [CertArith α]

/-- An upper bound of `sup_{real} ‖D((2π)^d P)‖`: `(2π)^d ≤ ballPiHi d`, `2π ≤ 2 piUpQ`. -/
def rowDerivUp (n : ℕ) (d : ℤ) (P : Option (CertRealPoly α)) : α :=
  upMul (ofRatUp (ballPiHi d * (2 * piUpQ))) (optDerivUp n P)

/-- An upper bound of `sup_{real} |(2π)^d P|`. -/
def rowMagUp (d : ℤ) (P : Option (CertRealPoly α)) : α :=
  upMul (ofRatUp (ballPiHi d)) (optMagUp P)

/-- **TF2**: the energy level is the initial point's, `E₀ = (κ/ℓ) H₁₁(Table 3)` (exact). -/
def checkEnergyLevel (c : TorusCertificate 2 α) : Bool :=
  decide (c.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ)

/-- **TF4 (real-torus form) and TR1**: `0 ≤ λ`, `λ ρ∞ + disp < ρ∞`, and every angle row of the
emitted embedding has `sup_{real} ‖DU_i‖ ≤ λ`. -/
def checkAngleRowsReal (c : TorusCertificate 2 α) (lam : ℚ) : Bool :=
  decide (0 ≤ lam) && decide (lam * c.params.rhoInf + c.params.disp < c.params.rhoInf) &&
    (List.range 2).all fun i =>
      ble (rowDerivUp 2 (c.emb.angleDeg.getD i 0) c.emb.angle[i]?) (ofRatDown lam)

/-- **TF5**: `0 ≤ Λ` and the action row `a₁` of the emitted embedding has
`sup_{real} ‖DA₁‖ ≤ Λ`. -/
def checkActRow (c : TorusCertificate 2 α) (Lam : ℚ) : Bool :=
  decide (0 ≤ Lam) &&
    ble (rowDerivUp 2 (c.emb.actionDeg.getD 0 0) c.emb.action[0]?) (ofRatDown Lam)

/-- **TF6**: every angle displacement of the emitted embedding is at most `Ū` on real angles. -/
def checkAngleSup (c : TorusCertificate 2 α) (Ubar : ℚ) : Bool :=
  (List.range 2).all fun i =>
    ble (rowMagUp (c.emb.angleDeg.getD i 0) c.emb.angle[i]?) (ofRatDown Ubar)

/-- The action coordinate of `K` is its action component, so its derivative is the component's. -/
theorem fderiv_eval_snd_apply {n : ℕ} (K : CertEmbedding α) (z w : Fin n → ℂ) (i : Fin n) :
    (fderiv ℂ (K.eval n) z w).2 i = fderiv ℂ (K.actionAt n i.val) z w := by
  have hd := (CertEmbedding.differentiable_eval n K z).hasFDerivAt
  have h1 : HasFDerivAt (fun θ => (K.eval n θ).2 i)
      (((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ))).comp (fderiv ℂ (K.eval n) z)) z :=
    (((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ))).hasFDerivAt).comp z hd
  have e : (fun θ => (K.eval n θ).2 i) = K.actionAt n i.val :=
    funext fun θ => CertEmbedding.eval_snd n K θ i
  rw [e] at h1
  have := congrArg (fun L => L w) h1.fderiv
  simpa using this.symm

section Lawful

variable [LawfulCertArith α]

theorem norm_fderiv_realComp_le_rowDerivUp {n : ℕ} (d : ℤ) (P : Option (CertRealPoly α))
    (x : Fin n → ℝ) :
    ‖fderiv ℂ (realComp n d P) (realInclusion n x)‖ ≤ val (rowDerivUp n d P) := by
  have h := norm_fderiv_realComp_real_le d P x
  have hpi : (2 * Real.pi : ℝ) ≤ 2 * (piUpQ : ℝ) := by linarith [pi_lt_piUpQ]
  have hD := optDerivUp_nonneg (n := n) P
  have hB := (ballPiHi_pos d).le
  have hq := LawfulCertArith.ofRatUp_ge (α := α) (ballPiHi d * (2 * piUpQ))
  have hm := LawfulCertArith.upMul_ge (ofRatUp (ballPiHi d * (2 * piUpQ))) (optDerivUp n P)
    ((by push_cast; exact mul_nonneg hB (by norm_num [piUpQ]) :
      (0 : ℝ) ≤ ((ballPiHi d * (2 * piUpQ) : ℚ) : ℝ)).trans hq) hD
  push_cast at hq
  unfold rowDerivUp
  calc ‖fderiv ℂ (realComp n d P) (realInclusion n x)‖
      ≤ (ballPiHi d : ℝ) * (2 * Real.pi * val (optDerivUp n P)) := h
    _ ≤ ((ballPiHi d : ℝ) * (2 * piUpQ)) * val (optDerivUp n P) := by
        rw [← mul_assoc]; gcongr
    _ ≤ val (ofRatUp (ballPiHi d * (2 * piUpQ))) * val (optDerivUp n P) := by gcongr
    _ ≤ _ := hm

theorem norm_realComp_le_rowMagUp {n : ℕ} (d : ℤ) (P : Option (CertRealPoly α))
    (x : Fin n → ℝ) :
    ‖realComp n d P (realInclusion n x)‖ ≤ val (rowMagUp d P) := by
  have h := norm_realComp_real_le d P x
  have hq := LawfulCertArith.ofRatUp_ge (α := α) (ballPiHi d)
  have hm := LawfulCertArith.upMul_ge (ofRatUp (ballPiHi d)) (optMagUp P)
    ((ballPiHi_pos d).le.trans hq) (optMagUp_nonneg P)
  unfold rowMagUp
  exact h.trans ((mul_le_mul_of_nonneg_right hq (optMagUp_nonneg P)).trans hm)

omit [CertArith α] [LawfulCertArith α] in
theorem checkEnergyLevel_sound {c : TorusCertificate 2 α} (h : checkEnergyLevel c = true) :
    c.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ := by
  simpa [checkEnergyLevel] using h

/-- **Soundness of the real-torus angle check**: `AngleNearId c λ` and the graph margin. -/
theorem checkAngleRowsReal_sound {c : TorusCertificate 2 α} {lam : ℚ}
    (h : checkAngleRowsReal c lam = true) (hρ : (0 : ℝ) < c.params.rhoInf) :
    AngleNearId c lam ∧ lam + corr c < 1 := by
  simp only [checkAngleRowsReal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hl0, hm⟩, hrows⟩ := h
  have hl0' : (0 : ℝ) ≤ lam := by exact_mod_cast hl0
  refine ⟨⟨hl0', fun x v => ?_⟩, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hl0' (norm_nonneg v))).2 fun i => ?_
    have e : ((fderiv ℂ c.K (realInclusion 2 x) (realInclusion 2 v)).1 -
        realInclusion 2 v) i = fderiv ℂ (c.emb.angleAt 2 i.val) (realInclusion 2 x)
          (realInclusion 2 v) := by
      rw [Pi.sub_apply, TorusCertificate.K, fderiv_eval_fst_apply]
      ring
    rw [e]
    refine ((fderiv ℂ (c.emb.angleAt 2 i.val) (realInclusion 2 x)).le_opNorm _).trans ?_
    rw [norm_realInclusion]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    have hrow := hrows i.val i.isLt
    exact (norm_fderiv_realComp_le_rowDerivUp _ _ x).trans
      ((LawfulCertArith.ble_sound _ _ hrow).trans (LawfulCertArith.ofRatDown_le lam))
  · have hρ' : (0 : ℚ) < c.params.rhoInf := by exact_mod_cast hρ
    simp only [corr]
    have : c.params.disp / c.params.rhoInf < 1 - lam := by
      rw [div_lt_iff₀ hρ']; linarith
    linarith

/-- **Soundness of the action-row check** (TF5). -/
theorem checkActRow_sound {c : TorusCertificate 2 α} {Lam : ℚ} (h : checkActRow c Lam = true) :
    0 ≤ (Lam : ℝ) ∧ ∀ x v : Fin 2 → ℝ,
      ‖(fderiv ℂ c.K (realInclusion 2 x) (realInclusion 2 v)).2 0‖ ≤ Lam * ‖v‖ := by
  simp only [checkActRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hL0, hrow⟩ := h
  refine ⟨by exact_mod_cast hL0, fun x v => ?_⟩
  rw [TorusCertificate.K, fderiv_eval_snd_apply]
  refine ((fderiv ℂ (c.emb.actionAt 2 0) (realInclusion 2 x)).le_opNorm _).trans ?_
  rw [norm_realInclusion]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
  exact (norm_fderiv_realComp_le_rowDerivUp _ _ x).trans
    ((LawfulCertArith.ble_sound _ _ hrow).trans (LawfulCertArith.ofRatDown_le Lam))

/-- **Soundness of the angle-displacement check** (TF6). -/
theorem checkAngleSup_sound {c : TorusCertificate 2 α} {Ubar : ℚ}
    (h : checkAngleSup c Ubar = true) (x : Fin 2 → ℝ) :
    ‖(c.K (realInclusion 2 x)).1 - realInclusion 2 x‖ ≤ Ubar := by
  simp only [checkAngleSup, List.all_eq_true, List.mem_range] at h
  have hU0 : (0 : ℝ) ≤ Ubar := by
    have := (norm_nonneg _).trans ((norm_realComp_le_rowMagUp (c.emb.angleDeg.getD 0 0)
      c.emb.angle[0]? x).trans ((LawfulCertArith.ble_sound _ _ (h 0 (by norm_num))).trans
        (LawfulCertArith.ofRatDown_le Ubar)))
    exact this
  refine (pi_norm_le_iff_of_nonneg hU0).2 fun i => ?_
  have e : ((c.K (realInclusion 2 x)).1 - realInclusion 2 x) i =
      c.emb.angleAt 2 i.val (realInclusion 2 x) := by
    rw [Pi.sub_apply, TorusCertificate.K, CertEmbedding.eval_fst]
    ring
  rw [e]
  exact (norm_realComp_le_rowMagUp _ _ x).trans
    ((LawfulCertArith.ble_sound _ _ (h i.val i.isLt)).trans (LawfulCertArith.ofRatDown_le Ubar))

/-- **`TorusFacts c` from passing checks** (TF2–TF6, TR1), the static and Hamiltonian-bound
sub-checks of the certifier, and the Hamiltonian identity (TF1). -/
def torusFacts_of_checks {c : TorusCertificate 2 α} (hid : IsLG00Ham c.H)
    (hs : checkStatic c = true) (hh : checkHamBounds c = true) {lam Lam Ubar : ℚ}
    (hE : checkEnergyLevel c = true) (hA : checkAngleRowsReal c lam = true)
    (hL : checkActRow c Lam = true) (hU : checkAngleSup c Ubar = true) : TorusFacts c :=
  have hang := checkAngleRowsReal_sound hA (checkStatic_sound hs).hρinf
  { lam := lam
    Lam := Lam
    Ubar := Ubar
    ham := hid
    energy := checkEnergyLevel_sound hE
    static := hs
    holo := isRealHolo_of_checkHamBounds hs hh
    angle := hang.1
    act := checkActRow_sound hL
    supU := checkAngleSup_sound hU
    tr1 := hang.2 }

end Lawful

end LG00.Confinement
