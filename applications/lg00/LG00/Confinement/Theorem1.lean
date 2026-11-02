/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Final.Assembly
public import LG00B.TP.Main
public import LG00B.TPP.Main

/-!
# LG00-CONF: LG00's Theorem 1 for the model (11), hypothesis free

Locatelli–Giorgilli (Celest. Mech. Dyn. Astron. 78 (2000) 47–74), Theorem 1, for the secular model
(11) with the Table 3 point (deviation D-CONF-1):
* both certificate Hamiltonians are (11) in the chart, and both certified energy levels are the
  orbit's, `E₀ = (κ/ℓ) H₁₁(Table 3)`;
* the solution of Hamilton's equations of (11) through the Table 3 point exists for all time, and
  every local solution through that point is its restriction. It keeps its energy and keeps its
  normal-mode actions in the box's intervals;
* the certified KAM tori `T′` (window `Γ′`) and `T″` (window `Γ″`) are graphs over the angles. In
  the chart the orbit stays strictly between them: at every time, its action `a₁` is strictly above
  `T′`'s and strictly below `T″`'s over its own angle.

`lg00_confinement` (design section 7, Revision C; AUDIT-LG00-CONF-PACKED-1 C1, C2) applies
`lg00_confinement_of_tori` (`LG00.Confinement.Final.Assembly`) to the packed route's theorems about
LG00's own certificates (kamx-pk-cons' bridge `LG00B`, from kamx-pk-gen's jet route):
- `LG00.TP.lg00_kamTorusStatement_packed` and `LG00.TPP.lg00_kamTorusStatement_packed`, the
  two-conjunct forms of the torus theorems (AUDIT-LG00-T2-STMT-1 F1);
- `LG00.TPP.lg00_hamBounds_packed`, `T″`'s Hamiltonian bounds.

It rebuilds the per-torus facts from the same checks (`torusFacts_of_checks`) for the graph
property (`bijective_angle_of_torusFacts`) and the energy levels (`E0_eq_orbitEnergy`).

This module cannot sit in `LG00.Confinement.Main`, which the torus theorems' modules import.
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM KAM.Certificate KAM.Application CertArith

/-- **A certified LG00 torus is a graph over the angles**: with its per-torus facts, the angle map
`θ ↦ (Re K∞(ι θ)).1` is a bijection of `ℝ²` (kamx-adapt's `CertifiedTorusAt.isAngleGraph`). -/
theorem bijective_angle_of_torusFacts {α : Type} [CertArith α] [LawfulCertArith α]
    {c : TorusCertificate 2 α} {ω : Fin 2 → ℝ}
    {Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)} {sinf : ℝ}
    (hT : lg00TorusWith c ω Kinf sinf) (F : TorusFacts c) :
    Function.Bijective fun θ : Fin 2 → ℝ => (realRestriction Kinf θ).1 :=
  (CertifiedTorusAt.isAngleGraph (c := c) hT F.static F.angle F.small).bijective

/-- **The energy pin in the orbit's terms**: `E₀ = (κ/ℓ) E*` with `E* = H₁₁(Table 3)`. -/
theorem E0_eq_orbitEnergy {α : Type} [CertArith α] {c : TorusCertificate 2 α}
    (h : c.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ) :
    ((c.params.E0 : ℚ) : ℝ) =
      ((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 lg00Table3.1 lg00Table3.2 := by
  rw [h, lg00H11_table3]
  push_cast
  ring

/-- **LG00's Theorem 1 for the model (11)**: the certificates `LG00.TP.lg00Cert`,
`LG00.TPP.lg00Cert` are of (11) on the orbit's energy level; the orbit of the Table 3 point is
global, unique, on its energy level, with normal-mode actions in the box; and it is confined
between the certified KAM tori `T′` and `T″` (frequencies in LG00's windows `Γ′`, `Γ″`,
eq. (51)), which are graphs over the angles, `T′` below and `T″` above in `a₁` over the orbit's
angle at every time. -/
theorem lg00_confinement :
    IsLG00Ham LG00.TP.lg00Cert.H ∧ IsLG00Ham LG00.TPP.lg00Cert.H ∧
    ((LG00.TP.lg00Cert.params.E0 : ℚ) : ℝ) =
      ((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 lg00Table3.1 lg00Table3.2 ∧
    ((LG00.TPP.lg00Cert.params.E0 : ℚ) : ℝ) =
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
        lg00TorusWith LG00.TP.lg00Cert lg00OmegaStar K₁ s₁ ∧ lg00WindowTP s₁ ∧
        lg00TorusWith LG00.TPP.lg00Cert lg00OmegaStarPP K₂ s₂ ∧ lg00WindowTPP s₂ ∧
        Function.Bijective (fun θ : Fin 2 → ℝ => (realRestriction K₁ θ).1) ∧
        Function.Bijective (fun θ : Fin 2 → ℝ => (realRestriction K₂ θ).1) ∧
        ∀ t, ∃ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), p ∈ lg00PositivePhase ∧ lg00Psi p = z t ∧
          ∀ θ₁ θ₂ : Fin 2 → ℝ, (realRestriction K₁ θ₁).1 = p.1 →
            (realRestriction K₂ θ₂).1 = p.1 →
              (realRestriction K₁ θ₁).2 0 < p.2 0 ∧ p.2 0 < (realRestriction K₂ θ₂).2 0 := by
  have F₁ : TorusFacts LG00.TP.lg00Cert :=
    torusFacts_of_checks LG00.TP.lg00_kamTorusStatement_packed.1 LG00.TP.lg00_checkStatic
      LG00.TP.lg00_hamBounds LG00.TP.conf_energy LG00.TP.conf_angle LG00.TP.conf_act
      LG00.TP.conf_sup LG00.TP.conf_range
  have F₂ : TorusFacts LG00.TPP.lg00Cert :=
    torusFacts_of_checks LG00.TPP.lg00_kamTorusStatement_packed.1 LG00.TPP.lg00_checkStatic
      LG00.TPP.lg00_hamBounds_packed LG00.TPP.conf_energy LG00.TPP.conf_angle
      LG00.TPP.conf_act LG00.TPP.conf_sup LG00.TPP.conf_range
  obtain ⟨z, h0, hz, hu, hen, hI, K₁, K₂, s₁, s₂, hT₁, hW₁, hT₂, hW₂, hb⟩ :=
    lg00_confinement_of_tori LG00.TP.lg00_kamTorusStatement_packed
      LG00.TPP.lg00_kamTorusStatement_packed LG00.TPP.lg00_hamBounds_packed
  have hG₁ := bijective_angle_of_torusFacts hT₁ F₁
  have hG₂ := bijective_angle_of_torusFacts hT₂ F₂
  refine ⟨F₁.ham, F₂.ham, E0_eq_orbitEnergy F₁.energy, E0_eq_orbitEnergy F₂.energy, z, h0, hz,
    hu, hen, hI, K₁, K₂, s₁, s₂, hT₁, hW₁, hT₂, hW₂, hG₁, hG₂, fun t => ?_⟩
  obtain ⟨p, hp, hΨ, θ₁, θ₂, h₁, h₂, hlo, hhi⟩ := hb t
  refine ⟨p, hp, hΨ, fun θ₁' θ₂' h₁' h₂' => ?_⟩
  obtain rfl : θ₁' = θ₁ := hG₁.1 (h₁'.trans h₁.symm)
  obtain rfl : θ₂' = θ₂ := hG₂.1 (h₂'.trans h₂.symm)
  exact ⟨hlo, hhi⟩

end LG00.Confinement
