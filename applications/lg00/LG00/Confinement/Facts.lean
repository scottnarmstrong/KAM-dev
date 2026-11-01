/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Application.GraphCert
public import LG00.Confinement.InitialPoint
public import LG00.Confinement.Field

/-!
# LG00-CONF: the certificate-side facts of the confinement theorem

The named facts the LG00 instance takes besides the two certified-torus statements
(`docs/campaign/design/LG00-CONFINEMENT.md`, section 4, revision 2). They are statements about the
certificates' own data (their Hamiltonian expression, parameters, domain and emitted embedding
`c.K`), about LG00's chart Hamiltonian `lg00Hc` on an action box, and rational inequalities; never
about the exact tori.

* `IsLG00Ham h`: `h` is LG00's (11) in the certificate's chart at real positive-action points
  (conjunct 1 of the certified-torus statements: `h(θ, a) = (κ/ℓ) H₁₁(Ψ(θ, a))`).
* `TorusFacts c` (TF1–TF6, TR1): the chart (`IsLG00Ham c.H`), the energy `E₀ = (κ/ℓ) E*` of the
  initial point, the static check, the certified Hamiltonian facts, the graph condition
  `AngleNearId c λ` (kamx-adapt), the `a₁`-row bound `Λ`, the angle-displacement bound `Ū`, and the
  graph margin `λ + disp/ρ∞ < 1`.
* `LowerFacts c` / `UpperFacts c` (TF7, TR2): the emitted `a₁` at the initial angle, below `Â` /
  above `Ǎ`, with the localization error `(Λ + disp/ρ∞)(Ū + disp) + disp` (`TorusFacts.err`)
  separating the torus from the initial point's `a₀,₁`.
* `LG00ConfFacts c₁ c₂` (`c₁` the certificate of `T′`, `c₂` of `T″`; CF1–CF3, RB1–RB4): the
  action box `[α, β]` in positive actions, the derivative bounds `∂Hc/∂a₂ ≤ −m < 0` and
  `|∂Hc/∂a₁| ≤ M` on it, the tori's ranges (from the domain clause: `centre ± (radius − μ/2)`)
  inside it, the cone inequalities, and the initial point in it. The tori's ranges are the fields
  `lo`, `hi` of `TorusFacts`, justified by `TorusRange` (the domain clause, or kamx-adapt's
  real-torus action-range check, coordinatewise).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

open KAM KAM.Certificate KAM.Application

/-- **`h` is LG00's Hamiltonian (11) in the certificate's chart**: at every real point with positive
actions, `h(θ, a) = (κ/ℓ) H₁₁(ξ(θ, a), η(θ, a))` (conjunct 1 of the certified-torus statements,
LG00-PHYS's `lg00_ham_identity` for `lg00Ham`). -/
def IsLG00Ham (h : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
    h (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
      ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)

variable {α : Type} [CertArith α]

/-- The Cauchy correction at real points, `disp/ρ∞`. -/
def corr (c : TorusCertificate 2 α) : ℚ := c.params.disp / c.params.rhoInf

/-- The lower end of the torus range in the action `aⱼ`, from the domain clause:
`centreⱼ − radiusⱼ + μ/2`. -/
def rangeLo (c : TorusCertificate 2 α) (j : Fin 2) : ℚ :=
  c.centre.getD j 0 - c.radius.getD j 0 + c.params.μ / 2

/-- The upper end of the torus range in the action `aⱼ`: `centreⱼ + radiusⱼ − μ/2`. -/
def rangeHi (c : TorusCertificate 2 α) (j : Fin 2) : ℚ :=
  c.centre.getD j 0 + c.radius.getD j 0 - c.params.μ / 2

/-- **The torus range in each action is justified by certificate data**, coordinatewise: either
`[lo_j, hi_j]` contains the domain-clause range `[rangeLo c j, rangeHi c j]`, or the emitted real
torus has `|A_j − ctr| ≤ r` at every real angle (kamx-adapt's `checkActionRangeReal`) and
`[lo_j, hi_j]` contains `[ctr − r − disp, ctr + r + disp]`. -/
def TorusRange (c : TorusCertificate 2 α) (lo hi : Fin 2 → ℚ) : Prop :=
  ∀ j : Fin 2, (lo j ≤ rangeLo c j ∧ rangeHi c j ≤ hi j) ∨
    ∃ ctr r : ℚ, (∀ x : Fin 2 → ℝ, ‖(c.K (realInclusion 2 x)).2 j - ((ctr : ℝ) : ℂ)‖ ≤ r) ∧
      lo j ≤ ctr - r - c.params.disp ∧ ctr + r + c.params.disp ≤ hi j

/-- **Per-torus facts** (TF1–TF6, TR1, and the torus range). -/
structure TorusFacts (c : TorusCertificate 2 α) where
  /-- the angle-block constant of the graph condition -/
  lam : ℚ
  /-- the `a₁`-row constant -/
  Lam : ℚ
  /-- the angle-displacement bound -/
  Ubar : ℚ
  /-- the lower end of the torus range in the actions -/
  lo : Fin 2 → ℚ
  /-- the upper end of the torus range in the actions -/
  hi : Fin 2 → ℚ
  /-- the torus range, from the domain clause or an action-range check -/
  range : TorusRange c lo hi
  /-- TF1: the certificate Hamiltonian is LG00's (11) in the chart (one chart for both tori) -/
  ham : IsLG00Ham c.H
  /-- TF2: the energy level of the initial point, `E₀ = (κ/ℓ) H₁₁(Table 3)` -/
  energy : c.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ
  /-- TF3: the static check -/
  static : checkStatic c = true
  /-- TF3: the certified Hamiltonian facts -/
  holo : IsRealHolo c.D c.H
  /-- TF4: the graph condition (kamx-adapt) -/
  angle : AngleNearId c lam
  /-- TF5: the `a₁`-row of `DK` at real points -/
  act : 0 ≤ (Lam : ℝ) ∧ ∀ x v : Fin 2 → ℝ,
    ‖(fderiv ℂ c.K (realInclusion 2 x) (realInclusion 2 v)).2 0‖ ≤ Lam * ‖v‖
  /-- TF6: the angle displacement at real points -/
  supU : ∀ x : Fin 2 → ℝ, ‖(c.K (realInclusion 2 x)).1 - realInclusion 2 x‖ ≤ Ubar
  /-- TR1: the graph margin -/
  tr1 : lam + corr c < 1

/-- The localization error `(Λ + disp/ρ∞)(Ū + disp) + disp`. -/
def TorusFacts.err {c : TorusCertificate 2 α} (F : TorusFacts c) : ℚ :=
  (F.Lam + corr c) * (F.Ubar + c.params.disp) + c.params.disp

/-- **The lower torus** (`T′`): below the initial point in `a₁` at the initial angle (TF7, TR2). -/
structure LowerFacts (c : TorusCertificate 2 α) extends TorusFacts c where
  /-- the bound of the emitted `a₁` at the initial angle -/
  Ahat : ℚ
  /-- TF7 -/
  sep : ∀ θ, lg00IsInitAngle θ → ((c.K (realInclusion 2 θ)).2 0).re ≤ Ahat
  /-- TR2 -/
  tr2 : Ahat + toTorusFacts.err < lg00A0Q 0

/-- **The upper torus** (`T″`): above the initial point in `a₁` at the initial angle (TF7, TR2). -/
structure UpperFacts (c : TorusCertificate 2 α) extends TorusFacts c where
  /-- the bound of the emitted `a₁` at the initial angle -/
  Acheck : ℚ
  /-- TF7 -/
  sep : ∀ θ, lg00IsInitAngle θ → (Acheck : ℝ) ≤ ((c.K (realInclusion 2 θ)).2 0).re
  /-- TR2 -/
  tr2 : lg00A0Q 0 < Acheck - toTorusFacts.err

/-- **The certificate-side facts of the confinement theorem** (design section 4, revision 2). -/
structure LG00ConfFacts {α₁ α₂ : Type} [CertArith α₁] [CertArith α₂]
    (c₁ : TorusCertificate 2 α₁) (c₂ : TorusCertificate 2 α₂) where
  lower : LowerFacts c₁
  upper : UpperFacts c₂
  /-- the lower corner `α` of the action box `[α, β]` -/
  boxLo : Fin 2 → ℚ
  /-- the upper corner `β` of the action box -/
  boxHi : Fin 2 → ℚ
  /-- the lower bound of `−∂Hc/∂a₂` on the box -/
  m : ℚ
  /-- the bound of `|∂Hc/∂a₁|` on the box -/
  M : ℚ
  /-- CF1: the box lies in positive actions -/
  pos : ∀ j, 0 < lg00Ic j + lg00Ell * boxLo j
  /-- CF2 -/
  m_pos : 0 < m
  der₂ : ∀ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
    p.2 ∈ Set.Icc (fun j => (boxLo j : ℝ)) (fun j => (boxHi j : ℝ)) →
      fderiv ℝ lg00Hc p ((0 : Fin 2 → ℝ), Pi.single 1 1) ≤ -(m : ℝ)
  /-- CF3 -/
  der₁ : ∀ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
    p.2 ∈ Set.Icc (fun j => (boxLo j : ℝ)) (fun j => (boxHi j : ℝ)) →
      |fderiv ℝ lg00Hc p ((0 : Fin 2 → ℝ), Pi.single 0 1)| ≤ (M : ℝ)
  /-- RB1: both tori in the box -/
  rb1 : ∀ j, boxLo j ≤ lower.lo j ∧ lower.hi j ≤ boxHi j ∧
    boxLo j ≤ upper.lo j ∧ upper.hi j ≤ boxHi j
  /-- RB2: strictly inside in `a₁` -/
  rb2 : boxLo 0 < lower.lo 0 ∧ upper.hi 0 < boxHi 0
  /-- RB3: the cone -/
  rb3 : M * (max (upper.hi 0) (lower.hi 0) - lower.lo 0) < m * (boxHi 1 - lower.hi 1) ∧
    M * (max (upper.hi 0) (lower.hi 0) - lower.lo 0) < m * (lower.lo 1 - boxLo 1)
  /-- RB4: the initial point in the box -/
  rb4 : ∀ j, boxLo j ≤ lg00A0Q j ∧ lg00A0Q j ≤ boxHi j

end LG00.Confinement
