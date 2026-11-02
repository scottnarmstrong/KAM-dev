/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Theorem1
public import LG00Audit.TP.CertAudited
public import LG00Audit.TPP.CertAudited

/-!
# LG00's Theorem 1 about LG00's audited certificates

`lg00_confinement` with LG00's audited certificates in place of the release's, from the release's
theorem by definitional unfolding (they differ only in the advice and the witnesses, which the
statement does not read).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM KAM.Certificate KAM.Application CertArith

/-- `lg00_confinement` about LG00's audited certificates. -/
theorem lg00_confinement_audited :
    IsLG00Ham LG00.TP.Audited.lg00Cert.H ∧ IsLG00Ham LG00.TPP.Audited.lg00Cert.H ∧
    ((LG00.TP.Audited.lg00Cert.params.E0 : ℚ) : ℝ) =
      ((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 lg00Table3.1 lg00Table3.2 ∧
    ((LG00.TPP.Audited.lg00Cert.params.E0 : ℚ) : ℝ) =
      ((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 lg00Table3.1 lg00Table3.2 ∧
    ∃ z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      z 0 = lg00Table3 ∧ (∀ t, HasDerivAt z (lg00H11Field (z t)) t) ∧
      (∀ (a b : ℝ) (z' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)), a < 0 → 0 < b → z' 0 = lg00Table3 →
        (∀ t ∈ Set.Ioo a b, HasDerivAt z' (lg00H11Field (z' t)) t) →
          ∀ t ∈ Set.Ioo a b, z' t = z t) ∧
      (∀ t, lg00H11 (z t).1 (z t).2 = lg00H11 lg00Table3.1 lg00Table3.2) ∧
      (∀ t j, ((lg00Ic j + lg00Ell * lg00ConfBox.boxLo j : ℚ) : ℝ) < lg00NormalAction (z t) j ∧
        lg00NormalAction (z t) j < ((lg00Ic j + lg00Ell * lg00ConfBox.boxHi j : ℚ) : ℝ)) ∧
      ∃ (K₁ K₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (s₁ s₂ : ℝ),
        lg00TorusWith LG00.TP.Audited.lg00Cert lg00OmegaStar K₁ s₁ ∧ lg00WindowTP s₁ ∧
        lg00TorusWith LG00.TPP.Audited.lg00Cert lg00OmegaStarPP K₂ s₂ ∧ lg00WindowTPP s₂ ∧
        Function.Bijective (fun θ : Fin 2 → ℝ => (realRestriction K₁ θ).1) ∧
        Function.Bijective (fun θ : Fin 2 → ℝ => (realRestriction K₂ θ).1) ∧
        ∀ t, ∃ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), p ∈ lg00PositivePhase ∧ lg00Psi p = z t ∧
          ∀ θ₁ θ₂ : Fin 2 → ℝ, (realRestriction K₁ θ₁).1 = p.1 →
            (realRestriction K₂ θ₂).1 = p.1 →
              (realRestriction K₁ θ₁).2 0 < p.2 0 ∧ p.2 0 < (realRestriction K₂ θ₂).2 0 :=
  lg00_confinement

end LG00.Confinement
