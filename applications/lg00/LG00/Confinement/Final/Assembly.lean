/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Final.BoxCheck
public import LG00.Confinement.Final.Common
public import LG00.Confinement.Main
public import LG00.TP.Final.Static
public import LG00.TP.Balls.HamBounds
public import LG00.TPP.Final.Static

/-!
# LG00-CONF final assembly: the confinement theorem at LG00's two certificates

`lg00_confinement_of_tori`: `lg00_confinement_assembly` at `c₁ = LG00.TP.lg00Cert` (`T′`) and
`c₂ = LG00.TPP.lg00Cert` (`T″`), with the emitted constants (`lg00ConfData`, `lg00ConfBox`) and
every check discharged by its proof: LG00-T2's per-torus checks (`LG00.X.conf_*`), the static and
Hamiltonian checks of the certificates (`LG00.X.lg00_checkStatic`, `LG00.TP.lg00_hamBounds`), and
the box and common checks (`conf_boxDeriv`, `conf_commonChecks`). What is left as hypotheses: the
two torus statements and `T″`'s Hamiltonian bounds. The packed route provides all three
(`LG00.Confinement.Theorem1`).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM KAM.Certificate KAM.Application CertArith

/-- **LG00's Theorem 1 for the model (11) at the two certificates, from the two torus
statements** (and `T″`'s Hamiltonian bounds). -/
theorem lg00_confinement_of_tori
    (hT₁ : LG00TorusStatement LG00.TP.lg00Cert lg00OmegaStar lg00WindowTP)
    (hT₂ : LG00TorusStatement LG00.TPP.lg00Cert lg00OmegaStarPP lg00WindowTPP)
    (hh₂ : checkHamBounds LG00.TPP.lg00Cert = true) :
    ∃ z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      z 0 = lg00Table3 ∧ (∀ t, HasDerivAt z (lg00H11Field (z t)) t) ∧
      (∀ (a b : ℝ) (z' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)), a < 0 → 0 < b → z' 0 = lg00Table3 →
        (∀ t ∈ Set.Ioo a b, HasDerivAt z' (lg00H11Field (z' t)) t) →
          ∀ t ∈ Set.Ioo a b, z' t = z t) ∧
      (∀ t, lg00H11 (z t).1 (z t).2 = lg00H11 lg00Table3.1 lg00Table3.2) ∧
      (∀ t j, ((lg00Ic j + lg00Ell * lg00ConfBox.boxLo j : ℚ) : ℝ) < lg00NormalAction (z t) j ∧
        lg00NormalAction (z t) j < ((lg00Ic j + lg00Ell * lg00ConfBox.boxHi j : ℚ) : ℝ)) ∧
      ∃ (K₁ K₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (s₁ s₂ : ℝ),
        lg00TorusWith LG00.TP.lg00Cert lg00OmegaStar K₁ s₁ ∧ lg00WindowTP s₁ ∧
        lg00TorusWith LG00.TPP.lg00Cert lg00OmegaStarPP K₂ s₂ ∧ lg00WindowTPP s₂ ∧
        ∀ t, ∃ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), p ∈ lg00PositivePhase ∧ lg00Psi p = z t ∧
          ∃ θ₁ θ₂ : Fin 2 → ℝ,
            (realRestriction K₁ θ₁).1 = p.1 ∧ (realRestriction K₂ θ₂).1 = p.1 ∧
            (realRestriction K₁ θ₁).2 0 < p.2 0 ∧ p.2 0 < (realRestriction K₂ θ₂).2 0 :=
  lg00_confinement_assembly hT₁ hT₂ LG00.TP.lg00ConfData LG00.TPP.lg00ConfData lg00ConfBox
    LG00.TP.lg00_checkStatic LG00.TP.lg00_hamBounds LG00.TPP.lg00_checkStatic hh₂
    LG00.TP.conf_energy LG00.TPP.conf_energy LG00.TP.conf_angle LG00.TPP.conf_angle
    LG00.TP.conf_act LG00.TPP.conf_act LG00.TP.conf_sup LG00.TPP.conf_sup
    LG00.TP.conf_sep LG00.TPP.conf_sep LG00.TP.conf_tr2 LG00.TPP.conf_tr2
    LG00.TP.conf_range LG00.TPP.conf_range conf_boxDeriv conf_commonChecks

end LG00.Confinement
