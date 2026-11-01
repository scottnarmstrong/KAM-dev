/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.TPP.Final.Check
public import LG00.TPP.Final.Freq
public import LG00.Physical.HamIdentity
public import KAM.CertificateSharp.V2.RouteARefinedS

/-!
# LG00 T″: the torus theorem (generated)

The statement of `docs/campaign/handoffs/LG00-T2-STATEMENT.md`;
`scripts/sjs/lg00cert/lg00_emit_main.py`.
-/

@[expose] public noncomputable section

namespace LG00.TPP

open KAM KAM.Certificate LG00 LG00.Confinement KAM.CertificateSharp.V2

/-- **A KAM torus of LG00's secular Sun–Jupiter–Saturn model (11) on the energy level of LG00's
Table 3 point, with frequency inside LG00's segment `Γ″`** (eq. (51)): the model-(11) counterpart
of LG00's `T″` (deviation D-CONF-1: LG00's Theorem 1 is stated for their Hamiltonian (19),
truncated at order 70, with the Table 4 data).

1. The certificate's Hamiltonian is exactly LG00's (11) in the chart `Ψ`, scaled by `κ/ℓ`.
2. The certificate's energy level is `E₀ = (κ/ℓ) H₁₁(Table 3)`, exactly (`lg00EStarQ`).
3. There are `K∞`, `s∞` with `lg00TorusWith lg00Cert lg00OmegaStarPP K∞ s∞` (the landed
   `CertifiedTorus`: an analytic, primary, real torus invariant for the flow of `lg00Cert.H` with
   frequency `s∞ ω*`, on the energy level `E₀`), and its physical frequency
   `ω₂ = (s∞/s₀) ω₂,centre` lies in `Γ″`:
   `|1 + ω₂/0.00025790797112834715| ≤ 5·10⁻¹⁰`.

Proved from the kernel check of `lg00Cert` at route A refined with the certified sharp sites
(`lg00_check`, `checkTorusCertificateV2_sound`), `lg00Ham_identity`, and the window lemma. -/
theorem lg00_kamTorus :
    (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧
    lg00Cert.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ ∧
    ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),
      lg00TorusWith lg00Cert lg00OmegaStarPP Kinf sinf ∧
      |1 + (sinf / ((1000001 / 1000000 : ℚ) : ℝ)) * (-0.00025790797112834715 : ℝ) /
        0.00025790797112834715| ≤ 5e-10 := by
  refine ⟨lg00Ham_identity, by decide +kernel, ?_⟩
  obtain ⟨Kinf, sinf, h⟩ := (lg00_certifiedTorus_iff lg00Cert lg00OmegaStarPP).mp
    (checkTorusCertificateV2_sound routeV2AllS lg00_check lg00_freqEncloses lg00_diophantine)
  exact ⟨Kinf, sinf, h, lg00_window h.2.2.2.2.2.2.2.2.2.2⟩

/-- `lg00_kamTorus` in the form of LG00-CONF's assembly. -/
theorem lg00_kamTorusStatement : LG00TorusStatement lg00Cert lg00OmegaStarPP lg00WindowTPP :=
  ⟨lg00_kamTorus.1, lg00_kamTorus.2.2⟩

/-- `checkStatic` of the main check (LG00-CONF TF3). -/
theorem conf_static : checkStatic lg00Cert = true := lg00_checkStatic

/-- `checkHamBounds` of the main check (LG00-CONF TF3). -/
theorem conf_hamBounds : checkHamBounds lg00Cert = true := lg00_hamBounds

end LG00.TPP
