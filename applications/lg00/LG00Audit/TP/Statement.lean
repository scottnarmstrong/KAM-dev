/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.TP.Main
public import LG00Audit.TP.CertAudited

/-!
# LG00 TP: the torus theorem about LG00's audited certificate

`lg00_kamTorus` and `lg00_kamTorusStatement` with LG00's audited certificate
`Audited.lg00Cert` in place of the release's `lg00Cert`, from the release's theorems by
definitional unfolding (the two certificates differ only in the advice and the witnesses, which
the statements do not read).
-/

@[expose] public noncomputable section

namespace LG00.TP

open KAM KAM.Certificate LG00 LG00.Confinement KAM.CertificateSharp.V2

/-- `lg00_kamTorus` about LG00's audited certificate. -/
theorem lg00_kamTorus_audited :
    (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
      Audited.lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧
    Audited.lg00Cert.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ ∧
    ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),
      lg00TorusWith Audited.lg00Cert lg00OmegaStar Kinf sinf ∧
      |1 + (sinf / ((1000001 / 1000000 : ℚ) : ℝ)) * (-0.000259234375151694060 : ℝ) /
        0.000259234375151694060| ≤ 5e-10 :=
  lg00_kamTorus

/-- `lg00_kamTorusStatement` about LG00's audited certificate. -/
theorem lg00_kamTorusStatement_audited :
    LG00TorusStatement Audited.lg00Cert lg00OmegaStar lg00WindowTP :=
  lg00_kamTorusStatement

end LG00.TP
