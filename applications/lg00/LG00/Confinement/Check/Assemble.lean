/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Check.InitEval
public import LG00.Confinement.Check.Box
public import LG00.Confinement.Instance

/-!
# LG00-CONF: the confinement facts from `Bool` checks

`lg00ConfFacts_of_checks`: `LG00ConfFacts c₁ c₂` (design section 4) from passing `Bool` checks on
the two certificates' data and the emitted constants (design section 4, revision 4), parametric in
the certificates:

* per torus: the certifier's `checkStatic`, `checkHamBounds`; `checkEnergyLevel` (TF2);
  kamx-adapt's real-torus graph check `checkAngleGraphReal` (TF4, TR1); `checkActRow` (TF5);
  `checkAngleSup` (TF6); `checkSepLower` / `checkSepUpper` (TF7, with `checkRhoEncl`);
  `checkTR2Lower` / `checkTR2Upper` (TR2);
* per torus, optional: `checkTorusRange` (the torus range from kamx-adapt's real-torus
  action-range check, if `actRange = some (ctr, r)`; trivially true for the domain clause);
* common: `checkBoxDeriv` on the lower certificate (CF2, CF3) and `checkConfCommon` (CF1, RB1–RB4);
* the Hamiltonian identity `IsLG00Ham c.H` (TF1) of both certificates, conjunct 1 of the
  certified-torus statements.

`lg00_confinement_of_checks`: the confinement theorem from the two certified-torus statements and
these checks.
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

open KAM KAM.Certificate KAM.Application CertArith

variable {α : Type} [CertArith α]

/-- The emitted constants of one torus. -/
structure TorusCheckData where
  /-- the graph constant `λ` -/
  lam : ℚ
  /-- the `a₁`-row constant `Λ` -/
  Lam : ℚ
  /-- the angle-displacement bound `Ū` -/
  Ubar : ℚ
  /-- the bound `Â` (lower torus) or `Ǎ` (upper torus) of the emitted `a₁` at the initial angle -/
  bound : ℚ
  /-- optional tighter torus range: `some (ctr, r)` for kamx-adapt's real-torus action-range check
  `|A_j − ctr_j| ≤ r_j`; `none` (default) for the domain clause -/
  actRange : Option ((Fin 2 → ℚ) × (Fin 2 → ℚ)) := none

/-- The localization error `(Λ + disp/ρ∞)(Ū + disp) + disp`. -/
def errQ (c : TorusCertificate 2 α) (d : TorusCheckData) : ℚ :=
  (d.Lam + corr c) * (d.Ubar + c.params.disp) + c.params.disp

/-- **TR2, lower torus**: `Â + err < a₀,₁`. -/
def checkTR2Lower (c : TorusCertificate 2 α) (d : TorusCheckData) : Bool :=
  decide (d.bound + errQ c d < lg00A0Q 0)

/-- **TR2, upper torus**: `a₀,₁ < Ǎ − err`. -/
def checkTR2Upper (c : TorusCertificate 2 α) (d : TorusCheckData) : Bool :=
  decide (lg00A0Q 0 < d.bound - errQ c d)

/-- **CF1, RB1–RB4** (exact rationals), with the tori's ranges `torusLo`, `torusHi` (the domain
clause, or the action ranges of `dᵢ.actRange`). -/
def checkConfCommon {α₁ α₂ : Type} [CertArith α₁] [CertArith α₂] (c₁ : TorusCertificate 2 α₁)
    (c₂ : TorusCertificate 2 α₂) (d₁ d₂ : TorusCheckData) (B : BoxData) : Bool :=
  let lo₁ := torusLo c₁ d₁.actRange
  let hi₁ := torusHi c₁ d₁.actRange
  let lo₂ := torusLo c₂ d₂.actRange
  let hi₂ := torusHi c₂ d₂.actRange
  decide ((∀ j, 0 < lg00Ic j + lg00Ell * B.boxLo j) ∧ 0 < B.m ∧
    (∀ j, B.boxLo j ≤ lo₁ j ∧ hi₁ j ≤ B.boxHi j ∧ B.boxLo j ≤ lo₂ j ∧ hi₂ j ≤ B.boxHi j) ∧
    (B.boxLo 0 < lo₁ 0 ∧ hi₂ 0 < B.boxHi 0) ∧
    (B.M * (max (hi₂ 0) (hi₁ 0) - lo₁ 0) < B.m * (B.boxHi 1 - hi₁ 1) ∧
      B.M * (max (hi₂ 0) (hi₁ 0) - lo₁ 0) < B.m * (lo₁ 1 - B.boxLo 1)) ∧
    (∀ j, B.boxLo j ≤ lg00A0Q j ∧ lg00A0Q j ≤ B.boxHi j))

variable {α₁ α₂ : Type} [CertArith α₁] [LawfulCertArith α₁] [CertArith α₂] [LawfulCertArith α₂]

/-- **The confinement facts from passing checks.** -/
def lg00ConfFacts_of_checks {c₁ : TorusCertificate 2 α₁} {c₂ : TorusCertificate 2 α₂}
    (ρd : InitAngleData) (d₁ d₂ : TorusCheckData) (B : BoxData)
    (hid₁ : IsLG00Ham c₁.H) (hid₂ : IsLG00Ham c₂.H)
    (hs₁ : checkStatic c₁ = true) (hh₁ : checkHamBounds c₁ = true)
    (hs₂ : checkStatic c₂ = true) (hh₂ : checkHamBounds c₂ = true)
    (hE₁ : checkEnergyLevel c₁ = true) (hE₂ : checkEnergyLevel c₂ = true)
    (hA₁ : checkAngleGraphReal c₁ d₁.lam = true) (hA₂ : checkAngleGraphReal c₂ d₂.lam = true)
    (hL₁ : checkActRow c₁ d₁.Lam = true) (hL₂ : checkActRow c₂ d₂.Lam = true)
    (hU₁ : checkAngleSup c₁ d₁.Ubar = true) (hU₂ : checkAngleSup c₂ d₂.Ubar = true)
    (hS₁ : checkSepLower c₁ ρd d₁.bound = true) (hS₂ : checkSepUpper c₂ ρd d₂.bound = true)
    (hT₁ : checkTR2Lower c₁ d₁ = true) (hT₂ : checkTR2Upper c₂ d₂ = true)
    (hR₁ : checkTorusRange c₁ d₁.actRange = true) (hR₂ : checkTorusRange c₂ d₂.actRange = true)
    (hB : checkBoxDeriv c₁ B = true) (hC : checkConfCommon c₁ c₂ d₁ d₂ B = true) :
    LG00ConfFacts c₁ c₂ :=
  have hC' := of_decide_eq_true hC
  have hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * (B.boxLo j : ℝ) := fun j => by
    have := hC'.1 j
    exact_mod_cast this
  have hD := checkBoxDeriv_sound hid₁ hB hpos
  { lower :=
      { toTorusFacts := torusFacts_of_checks hid₁ hs₁ hh₁ hE₁ hA₁ hL₁ hU₁ hR₁
        Ahat := d₁.bound
        sep := checkSepLower_sound hS₁
        tr2 := of_decide_eq_true hT₁ }
    upper :=
      { toTorusFacts := torusFacts_of_checks hid₂ hs₂ hh₂ hE₂ hA₂ hL₂ hU₂ hR₂
        Acheck := d₂.bound
        sep := checkSepUpper_sound hS₂
        tr2 := of_decide_eq_true hT₂ }
    boxLo := B.boxLo
    boxHi := B.boxHi
    m := B.m
    M := B.M
    pos := hC'.1
    m_pos := hC'.2.1
    der₂ := hD.1
    der₁ := hD.2
    rb1 := hC'.2.2.1
    rb2 := hC'.2.2.2.1
    rb3 := hC'.2.2.2.2.1
    rb4 := hC'.2.2.2.2.2 }

/-- **The confinement theorem from the two certified-torus statements and passing checks.** -/
theorem lg00_confinement_of_checks {c₁ : TorusCertificate 2 α₁} {c₂ : TorusCertificate 2 α₂}
    {ω₁ ω₂ : Fin 2 → ℝ} {P₁ P₂ : ℝ → Prop}
    (hT₁ : ∃ Kinf sinf, lg00TorusWith c₁ ω₁ Kinf sinf ∧ P₁ sinf)
    (hT₂ : ∃ Kinf sinf, lg00TorusWith c₂ ω₂ Kinf sinf ∧ P₂ sinf)
    (ρd : InitAngleData) (d₁ d₂ : TorusCheckData) (B : BoxData)
    (hid₁ : IsLG00Ham c₁.H) (hid₂ : IsLG00Ham c₂.H)
    (hs₁ : checkStatic c₁ = true) (hh₁ : checkHamBounds c₁ = true)
    (hs₂ : checkStatic c₂ = true) (hh₂ : checkHamBounds c₂ = true)
    (hE₁ : checkEnergyLevel c₁ = true) (hE₂ : checkEnergyLevel c₂ = true)
    (hA₁ : checkAngleGraphReal c₁ d₁.lam = true) (hA₂ : checkAngleGraphReal c₂ d₂.lam = true)
    (hL₁ : checkActRow c₁ d₁.Lam = true) (hL₂ : checkActRow c₂ d₂.Lam = true)
    (hU₁ : checkAngleSup c₁ d₁.Ubar = true) (hU₂ : checkAngleSup c₂ d₂.Ubar = true)
    (hS₁ : checkSepLower c₁ ρd d₁.bound = true) (hS₂ : checkSepUpper c₂ ρd d₂.bound = true)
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
  lg00_confinement_of hT₁ hT₂ (lg00ConfFacts_of_checks ρd d₁ d₂ B hid₁ hid₂ hs₁ hh₁ hs₂ hh₂
    hE₁ hE₂ hA₁ hA₂ hL₁ hL₂ hU₁ hU₂ hS₁ hS₂ hTR₁ hTR₂ hR₁ hR₂ hB hC)

end LG00.Confinement
