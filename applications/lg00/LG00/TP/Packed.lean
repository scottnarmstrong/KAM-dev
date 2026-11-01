/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.TP.Main
public import LG00.Confinement.Main
public import LG00.Confinement.InitialPoint

/-!
# LG00 TP: the packed route's theorems under the names the confinement assembly reads

The names and types of kamx-pk-cons' bridge `LG00B.TP.Main` (V2-PACKED-CONS-BRIDGE), which
stated the packed route's theorem about a copy of the certificate at LG00's constants. In the
release the packed route runs at LG00's own constants, so these are LG00's own theorems
(`LG00.TP.Main`), and no copy or bridge exists (LG00-RELEASE).
-/

@[expose] public noncomputable section

namespace LG00.TP

open KAM KAM.Certificate LG00 LG00.Confinement KAM.CertificateSharp.V2

/-- LG00's torus theorem (`lg00_kamTorus`, the committed statement), under the bridge's name. -/
theorem lg00_kamTorus_packed :
    (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧
    lg00Cert.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ ∧
    ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),
      lg00TorusWith lg00Cert lg00OmegaStar Kinf sinf ∧
      |1 + (sinf / ((1000001 / 1000000 : ℚ) : ℝ)) * (-0.000259234375151694060 : ℝ) /
        0.000259234375151694060| ≤ 5e-10 :=
  lg00_kamTorus

/-- `lg00_kamTorusStatement`, under the bridge's name. -/
theorem lg00_kamTorusStatement_packed : LG00TorusStatement lg00Cert lg00OmegaStar lg00WindowTP :=
  lg00_kamTorusStatement

/-- The landed `CertifiedTorus` of LG00's certificate, from the packed route. -/
theorem lg00_certifiedTorus_packed : CertifiedTorus lg00Cert lg00OmegaStar :=
  (lg00_certifiedTorus_iff lg00Cert lg00OmegaStar).mpr
    (let ⟨Kinf, sinf, h, _⟩ := lg00_kamTorus.2.2; ⟨Kinf, sinf, h⟩)

/-- LG00's Hamiltonian bounds (`checkHamBounds` of LG00's certificate), under the bridge's name. -/
theorem lg00_hamBounds_packed : checkHamBounds lg00Cert = true :=
  lg00_hamBounds

end LG00.TP
