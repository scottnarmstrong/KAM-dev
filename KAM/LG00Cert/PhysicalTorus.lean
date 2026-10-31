/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Main
public import KAM.LG00Cert.Physical.Orbits

/-!
# LG00-CERT: the physical torus (generated)

The closed corollary of `lg00_kamTorus` in LG00's
physical variables (`KAM/LG00Cert/Physical/Orbits.lean`).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.Planetary.LG00 KAM.LG00Cert.Physical

/-- **LG00's physical orbits on the certified torus**: a real-analytic, period-one torus `L`
solving Hamilton's equations of LG00's (11) with frequency inside the segment `Γ′` (LG00-PHYS's
`lg00_physical_orbits` applied to `lg00_kamTorus`). -/
theorem lg00_physical_torus :
    ∃ (L : (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (sinf : ℝ),
      1 < sinf ∧ sinf < (lg00Cert.params.σω : ℝ) ∧
      AnalyticOnNhd ℝ L Set.univ ∧
      (∀ (θ : Fin 2 → ℝ) (k : Fin 2 → ℤ), L (θ + fun j => (k j : ℝ)) = L θ) ∧
      (∀ θ : Fin 2 → ℝ, lg00H11 (L θ).1 (L θ).2 =
        (((lg00Ell / lg00Kappa : ℚ) * lg00Cert.params.E0 : ℚ) : ℝ)) ∧
      (∀ (θ : Fin 2 → ℝ) (t : ℝ), HasDerivAt
        (fun u : ℝ => L (θ + (u * sinf / (2 * Real.pi * (lg00Kappa : ℝ))) • lg00OmegaStar))
        (lg00H11Field
          (L (θ + (t * sinf / (2 * Real.pi * (lg00Kappa : ℝ))) • lg00OmegaStar))) t) ∧
      |1 + (sinf / (lg00Cert.params.s : ℝ)) * (-0.000259234375151694060 : ℝ) /
        0.000259234375151694060| ≤ 5e-10 ∧
      ∃ Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ),
        lg00TorusWith lg00Cert lg00OmegaStar Kinf sinf ∧
        ∀ θ : Fin 2 → ℝ, realRestriction Kinf θ ∈ lg00PositivePhase ∧
          L θ = (lg00Xi (realRestriction Kinf θ).1 (realRestriction Kinf θ).2,
            lg00Eta (realRestriction Kinf θ).1 (realRestriction Kinf θ).2)
  := lg00_physical_orbits lg00_kamTorus

end KAM.LG00Cert
