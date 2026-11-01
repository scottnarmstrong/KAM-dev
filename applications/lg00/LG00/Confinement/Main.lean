/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Check.Assemble
public import LG00.Confinement.Check.InitData

/-!
# LG00-CONF: the confinement theorem, assembled from LG00-T2's two tori

Locatelli–Giorgilli (Celest. Mech. Dyn. Astron. 78 (2000) 47–74), Theorem 1 for the secular model
(11): the orbit of the Table 3 point is trapped between two KAM tori `T′` (on `Γ′`) and `T″` (on
`Γ″`) of its energy surface (Sect. 4.3, p. 23).

* `LG00TorusStatement c ω P`: the shape of LG00-T2's two torus theorems (`LG00.TP.lg00_kamTorus`,
  `LG00.TPP.lg00_kamTorus`): conjunct 1 the Hamiltonian identity `IsLG00Ham c.H` (TF1), conjunct 2
  a certified torus `lg00TorusWith c ω K∞ s∞` whose scalar `s∞` satisfies the window `P`.
* `lg00WindowTP`, `lg00WindowTPP`: LG00's eq. (51) windows of `Γ′` and `Γ″`, with the physical
  `ω₂ = (s∞/s₀) ω₂,centre` and the ray scalar `s₀ = 1 + 10⁻⁶`.
* `lg00_confinement_assembly`: the confinement theorem from the two torus statements, the
  emitted constants (`TorusCheckData`, `BoxData`) and the passing checks; the initial-angle data are
  fixed (`lg00RhoData`).

The hypothesis-free `lg00_confinement` applies `lg00_confinement_assembly` to LG00-T2's theorems,
data and `decide +kernel` proofs of the checks; its exact text is in
`docs/campaign/design/LG00-CONFINEMENT.md`, section 7 (filled in when `LG00.TP`, `LG00.TPP` land).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

open KAM KAM.Certificate KAM.Application CertArith

/-- **The shape of LG00-T2's torus theorems**: the certificate Hamiltonian is LG00's (11) in the
chart (TF1), and there is a certified torus whose frequency scalar satisfies the window `P`. -/
def LG00TorusStatement {α : Type} [CertArith α] (c : TorusCertificate 2 α) (ω : Fin 2 → ℝ)
    (P : ℝ → Prop) : Prop :=
  IsLG00Ham c.H ∧ ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),
    lg00TorusWith c ω Kinf sinf ∧ P sinf

/-- **The window of `Γ′`** (LG00 eq. (51)): the physical `ω₂ = (s∞/s₀) ω₂,centre`
(`ω₂,centre = −0.000259234375151694060` rad/yr, `s₀ = 1 + 10⁻⁶`) satisfies
`|1 + ω₂/0.000259234375151694060| ≤ 5·10⁻¹⁰`. -/
def lg00WindowTP (sinf : ℝ) : Prop :=
  |1 + (sinf / ((1000001 / 1000000 : ℚ) : ℝ)) * (-0.000259234375151694060 : ℝ) /
    0.000259234375151694060| ≤ 5e-10

/-- **The window of `Γ″`** (LG00 eq. (51)): the physical `ω₂ = (s∞/s₀) ω₂,centre`
(`ω₂,centre = −0.00025790797112834715` rad/yr, `s₀ = 1 + 10⁻⁶`) satisfies
`|1 + ω₂/0.00025790797112834715| ≤ 5·10⁻¹⁰`. -/
def lg00WindowTPP (sinf : ℝ) : Prop :=
  |1 + (sinf / ((1000001 / 1000000 : ℚ) : ℝ)) * (-0.00025790797112834715 : ℝ) /
    0.00025790797112834715| ≤ 5e-10

variable {α₁ α₂ : Type} [CertArith α₁] [LawfulCertArith α₁] [CertArith α₂] [LawfulCertArith α₂]

/-- **LG00's Theorem 1 for the model (11), assembled**: from the two torus statements (`T′` lower,
`T″` upper in the action `a₁` at the initial angle), the emitted constants and the passing checks,
the solution through the Table 3 point exists for all time, is the restriction of every local
solution, keeps its energy and its normal-mode actions in explicit intervals, and stays strictly
between the two certified tori. -/
theorem lg00_confinement_assembly {c₁ : TorusCertificate 2 α₁} {c₂ : TorusCertificate 2 α₂}
    {ω₁ ω₂ : Fin 2 → ℝ} {P₁ P₂ : ℝ → Prop}
    (hT₁ : LG00TorusStatement c₁ ω₁ P₁) (hT₂ : LG00TorusStatement c₂ ω₂ P₂)
    (d₁ d₂ : TorusCheckData) (B : BoxData)
    (hs₁ : checkStatic c₁ = true) (hh₁ : checkHamBounds c₁ = true)
    (hs₂ : checkStatic c₂ = true) (hh₂ : checkHamBounds c₂ = true)
    (hE₁ : checkEnergyLevel c₁ = true) (hE₂ : checkEnergyLevel c₂ = true)
    (hA₁ : checkAngleGraphReal c₁ d₁.lam = true) (hA₂ : checkAngleGraphReal c₂ d₂.lam = true)
    (hL₁ : checkActRow c₁ d₁.Lam = true) (hL₂ : checkActRow c₂ d₂.Lam = true)
    (hU₁ : checkAngleSup c₁ d₁.Ubar = true) (hU₂ : checkAngleSup c₂ d₂.Ubar = true)
    (hS₁ : checkSepLower c₁ lg00RhoData d₁.bound = true)
    (hS₂ : checkSepUpper c₂ lg00RhoData d₂.bound = true)
    (hTR₁ : checkTR2Lower c₁ d₁ = true) (hTR₂ : checkTR2Upper c₂ d₂ = true)
    (hR₁ : checkTorusRange c₁ d₁.actRange = true) (hR₂ : checkTorusRange c₂ d₂.actRange = true)
    (hB : checkBoxDeriv c₁ B = true) (hC : checkConfCommon c₁ c₂ d₁ d₂ B = true) :
    ∃ z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      z 0 = lg00Table3 ∧ (∀ t, HasDerivAt z (lg00H11Field (z t)) t) ∧
      (∀ (a b : ℝ) (z' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)), a < 0 → 0 < b → z' 0 = lg00Table3 →
        (∀ t ∈ Set.Ioo a b, HasDerivAt z' (lg00H11Field (z' t)) t) →
          ∀ t ∈ Set.Ioo a b, z' t = z t) ∧
      (∀ t, lg00H11 (z t).1 (z t).2 = lg00H11 lg00Table3.1 lg00Table3.2) ∧
      (∀ t j, ((lg00Ic j + lg00Ell * B.boxLo j : ℚ) : ℝ) < lg00NormalAction (z t) j ∧
        lg00NormalAction (z t) j < ((lg00Ic j + lg00Ell * B.boxHi j : ℚ) : ℝ)) ∧
      ∃ (K₁ K₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (s₁ s₂ : ℝ),
        lg00TorusWith c₁ ω₁ K₁ s₁ ∧ P₁ s₁ ∧ lg00TorusWith c₂ ω₂ K₂ s₂ ∧ P₂ s₂ ∧
        ∀ t, ∃ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), p ∈ lg00PositivePhase ∧ lg00Psi p = z t ∧
          ∃ θ₁ θ₂ : Fin 2 → ℝ,
            (realRestriction K₁ θ₁).1 = p.1 ∧ (realRestriction K₂ θ₂).1 = p.1 ∧
            (realRestriction K₁ θ₁).2 0 < p.2 0 ∧ p.2 0 < (realRestriction K₂ θ₂).2 0 :=
  lg00_confinement_of_checks hT₁.2 hT₂.2 lg00RhoData d₁ d₂ B hT₁.1 hT₂.1 hs₁ hh₁ hs₂ hh₂
    hE₁ hE₂ hA₁ hA₂ hL₁ hL₂ hU₁ hU₂ hS₁ hS₂ hTR₁ hTR₂ hR₁ hR₂ hB hC

end LG00.Confinement
