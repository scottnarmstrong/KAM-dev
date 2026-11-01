/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Check.RealFourier
public import LG00.Confinement.Facts
public import KAM.Application.GraphCheck
public import KAM.Application.Observables

/-!
# LG00-CONF: the per-torus checks (TF2, TF4–TF6, TR1)

`Bool` checks on a certificate's own data, with their soundness, parametric in the certificate
(no data). They read the emitted embedding `c.K` on **real** angles only (`RealFourier`):

* `checkEnergyLevel c`: `E₀ = (κ/ℓ) H₁₁(Table 3)` (TF2);
* TF4 and TR1 come from kamx-adapt's real-torus graph check `checkAngleGraphReal c λ`
  (`KAM.Application.checkAngleGraphReal_sound`);
* `checkActRow c Λ`: the same bound for the action row `a₁` (TF5);
* `checkAngleSup c Ū`: each angle displacement `(2π)^{d} (|a₀| + Σ 2|c|) ≤ Ū` (TF6);
* `checkTorusRange c A`: the torus range in the actions, from the domain clause (`A = none`) or
  from kamx-adapt's real-torus action-range check `checkActionRangeReal` (`A = some (ctr, r)`:
  `[ctr − r − disp, ctr + r + disp]`, tighter);
* `torusFacts_of_checks`: `TorusFacts c` from these, `checkStatic`, `checkHamBounds` and the
  Hamiltonian identity `IsLG00Ham c.H` (TF1, conjunct 1 of the certified-torus statement).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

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

/-- **TF5**: `0 ≤ Λ` and the action row `a₁` of the emitted embedding has
`sup_{real} ‖DA₁‖ ≤ Λ`. -/
def checkActRow (c : TorusCertificate 2 α) (Lam : ℚ) : Bool :=
  decide (0 ≤ Lam) &&
    ble (rowDerivUp 2 (c.emb.actionDeg.getD 0 0) c.emb.action[0]?) (ofRatDown Lam)

/-- **TF6**: every angle displacement of the emitted embedding is at most `Ū` on real angles. -/
def checkAngleSup (c : TorusCertificate 2 α) (Ubar : ℚ) : Bool :=
  (List.range 2).all fun i =>
    ble (rowMagUp (c.emb.angleDeg.getD i 0) c.emb.angle[i]?) (ofRatDown Ubar)

/-- The lower end of the torus range: the domain clause, or `ctr − r − disp` (action route). -/
def torusLo (c : TorusCertificate 2 α) : Option ((Fin 2 → ℚ) × (Fin 2 → ℚ)) → Fin 2 → ℚ
  | none => rangeLo c
  | some (ctr, r) => fun j => ctr j - r j - c.params.disp

/-- The upper end of the torus range: the domain clause, or `ctr + r + disp` (action route). -/
def torusHi (c : TorusCertificate 2 α) : Option ((Fin 2 → ℚ) × (Fin 2 → ℚ)) → Fin 2 → ℚ
  | none => rangeHi c
  | some (ctr, r) => fun j => ctr j + r j + c.params.disp

/-- **The torus-range check**: nothing for the domain clause (`none`); kamx-adapt's real-torus
action-range check `|A_j − ctr_j| ≤ r_j` of the emitted torus for both actions (`some (ctr, r)`). -/
def checkTorusRange (c : TorusCertificate 2 α) : Option ((Fin 2 → ℚ) × (Fin 2 → ℚ)) → Bool
  | none => true
  | some (ctr, r) =>
    checkActionRangeReal c 0 (ctr 0) (r 0) && checkActionRangeReal c 1 (ctr 1) (r 1)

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

/-- **Soundness of the torus-range check.** -/
theorem checkTorusRange_sound {c : TorusCertificate 2 α} (hs : checkStatic c = true)
    {A : Option ((Fin 2 → ℚ) × (Fin 2 → ℚ))} (h : checkTorusRange c A = true) :
    TorusRange c (torusLo c A) (torusHi c A) := by
  intro j
  cases A with
  | none => exact Or.inl ⟨le_rfl, le_rfl⟩
  | some p =>
    obtain ⟨ctr, r⟩ := p
    simp only [checkTorusRange, Bool.and_eq_true] at h
    refine Or.inr ⟨ctr j, r j, fun x => ?_, le_rfl, le_rfl⟩
    fin_cases j
    · exact checkActionRangeReal_sound (i := (0 : Fin 2)) hs h.1 x
    · exact checkActionRangeReal_sound (i := (1 : Fin 2)) hs h.2 x

/-- **`TorusFacts c` from passing checks** (TF2–TF6, TR1, the torus range), the static and
Hamiltonian-bound sub-checks of the certifier, and the Hamiltonian identity (TF1). -/
def torusFacts_of_checks {c : TorusCertificate 2 α} (hid : IsLG00Ham c.H)
    (hs : checkStatic c = true) (hh : checkHamBounds c = true) {lam Lam Ubar : ℚ}
    {A : Option ((Fin 2 → ℚ) × (Fin 2 → ℚ))}
    (hE : checkEnergyLevel c = true) (hA : checkAngleGraphReal c lam = true)
    (hL : checkActRow c Lam = true) (hU : checkAngleSup c Ubar = true)
    (hR : checkTorusRange c A = true) : TorusFacts c :=
  have hang := checkAngleGraphReal_sound hs hA
  { lam := lam
    Lam := Lam
    Ubar := Ubar
    lo := torusLo c A
    hi := torusHi c A
    range := checkTorusRange_sound hs hR
    ham := hid
    energy := checkEnergyLevel_sound hE
    static := hs
    holo := isRealHolo_of_checkHamBounds hs hh
    angle := hang.1
    act := checkActRow_sound hL
    supU := checkAngleSup_sound hU
    tr1 := by
      have h := hang.2
      simp only [corr]
      exact_mod_cast h }

end Lawful

end LG00.Confinement
