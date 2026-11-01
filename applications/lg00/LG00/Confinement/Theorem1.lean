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
(11) with the Table 3 point (deviation D-CONF-1): the solution of Hamilton's equations of (11)
through the Table 3 point exists for all time, and every local solution through that point is its
restriction. It keeps its energy and keeps its normal-mode actions in the box's intervals. In the
chart, it stays strictly between the certified KAM tori `T′` (window `Γ′`) and `T″` (window `Γ″`)
of its energy surface.

`lg00_confinement` is `lg00_confinement_of_tori` (`LG00.Confinement.Final.Assembly`) applied to the
packed route's theorems about LG00's own certificates (kamx-pk-cons' bridge `LG00B`, from
kamx-pk-gen's jet route):
- `LG00.TP.lg00_kamTorusStatement_packed` and `LG00.TPP.lg00_kamTorusStatement_packed`, the
  two-conjunct forms of the torus theorems (AUDIT-LG00-T2-STMT-1 F1);
- `LG00.TPP.lg00_hamBounds_packed`, `T″`'s Hamiltonian bounds.

This module cannot sit in `LG00.Confinement.Main`, which the torus theorems' modules import.
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM KAM.Certificate KAM.Application CertArith

/-- **LG00's Theorem 1 for the model (11)**: the orbit of the Table 3 point is global, unique,
on its energy level, with normal-mode actions in the box, and confined between the certified KAM
tori `T′` and `T″` (certificates `LG00.TP.lg00Cert`, `LG00.TPP.lg00Cert`; frequencies in LG00's
windows `Γ′`, `Γ″`, eq. (51)). -/
theorem lg00_confinement :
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
  lg00_confinement_of_tori LG00.TP.lg00_kamTorusStatement_packed
    LG00.TPP.lg00_kamTorusStatement_packed LG00.TPP.lg00_hamBounds_packed

end LG00.Confinement
