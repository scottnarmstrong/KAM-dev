/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Frequency
public import KAM.Certificate.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# LG00-CERT: LG00's secular model and the certificate's chart

Locatelli–Giorgilli's secular Sun–Jupiter–Saturn Hamiltonian (11) (Celest. Mech. Dyn. Astron. 78
(2000) 47–74, "LG00"): its coefficient table (`lg00H11Table`, verbatim from Appendix A) and
polynomial (`lg00H11`); the certificate's chart (the scales `κ`, `ℓ`, the reference actions, the
normal-mode matrices, the total formula helpers `lg00X`, `lg00Y`, `lg00Xi`, `lg00Eta` and the source
chart `lg00Chart` on `lg00PositivePhase`); the reference frequencies `lg00OmegaStar` on LG00's
direction `Γ′` and `lg00OmegaStarPP` on `Γ″` (eq. (51)); `lg00TorusWith`, the landed
`CertifiedTorus` with its witnesses named (`lg00_certifiedTorus_iff`), for the window clause of the
final theorems. The binders are mapped to the paper in `docs/campaign/handoffs/LG00-STATEMENT.md`
(audit: AUDIT-LG00-STMT-1, PASS WITH CHANGES) and, for the tori `T′` and `T″`, in
`docs/campaign/handoffs/LG00-T2.md` (audit: AUDIT-LG00-T2-STMT-1, PASS WITH CHANGES).

Split from the generated draft `Main.lean` (LG00-SPLIT, 2026-10-31); hand-maintained from here on
(owner: LG00-PHYS). No proof holes.
-/

@[expose] public noncomputable section

namespace LG00

open KAM LG00

/-! ### LG00's Hamiltonian (11) -/

/-- **The coefficient table of LG00's eq. (11)** (Locatelli–Giorgilli, Celest. Mech. Dyn.
Astron. 78 (2000) 47–74, Appendix A), verbatim: `(c, i₁, i₂, j₁, j₂)` is the monomial
`c ξ₁^i₁ ξ₂^i₂ η₁^j₁ η₂^j₂`.
The 69 monomials of degrees 2, 4, 6 even in `η`; the additive constant is omitted, as in the paper
("it has no influence on the equations of motion"). Units: AU, year, `G = 1`, solar mass `(2π)²`
(LG00 Table 1). -/
def lg00H11Table : List (ℚ × ℕ × ℕ × ℕ × ℕ) :=
  [(-7.9817980076760655e-5, 2, 0, 0, 0), (-3.8147366852664142e-5, 1, 1, 0, 0),
    (-1.0268297004552840e-4, 0, 2, 0, 0), (-7.7243404322933866e-5, 0, 0, 2, 0),
    (-3.3707608458413656e-5, 0, 0, 1, 1), (-9.9999984803151030e-5, 0, 0, 0, 2),
    (-5.6436223750712493e-4, 4, 0, 0, 0), (-1.6416392742006527e-3, 3, 1, 0, 0),
    (-6.2973632765649690e-3, 2, 2, 0, 0), (-2.2899781169560516e-3, 2, 0, 2, 0),
    (-3.4760626376493233e-3, 2, 0, 1, 1), (-4.2185659067704027e-3, 2, 0, 0, 2),
    (-8.3857323933716650e-3, 1, 3, 0, 0), (-1.3039354499285056e-3, 1, 1, 2, 0),
    (-4.7425253805301244e-3, 1, 1, 1, 1), (-6.8531825574944021e-3, 1, 1, 0, 2),
    (-6.2286577646952779e-3, 0, 4, 0, 0), (-3.9500271580332256e-3, 0, 2, 2, 0),
    (-8.3527962865484184e-3, 0, 2, 1, 1), (-1.1373126532783053e-2, 0, 2, 0, 2),
    (-1.7268965474147260e-3, 0, 0, 4, 0), (-3.1475592574520577e-3, 0, 0, 3, 1),
    (-6.6349860468623900e-3, 0, 0, 2, 2), (-6.8332272847022573e-3, 0, 0, 1, 3),
    (-5.1387074709303473e-3, 0, 0, 0, 4), (-6.0701804574696823e-3, 6, 0, 0, 0),
    (-3.2119532714927534e-2, 5, 1, 0, 0), (-2.7549740027179186e-1, 4, 2, 0, 0),
    (-7.4777792652719661e-2, 4, 0, 2, 0), (-2.0878989193600397e-1, 4, 0, 1, 1),
    (-2.2556116819663772e-1, 4, 0, 0, 2), (-1.2799874137338532e0, 3, 3, 0, 0),
    (-2.1957803068778765e-1, 3, 1, 2, 0), (-1.0754609127577874e0, 3, 1, 1, 1),
    (-1.2525556241525955e0, 3, 1, 0, 2), (-3.0996153271501390e0, 2, 4, 0, 0),
    (-6.4320374599537216e-1, 2, 2, 2, 0), (-3.9977642968441485e0, 2, 2, 1, 1),
    (-4.7878280093164562e0, 2, 2, 0, 2), (-1.3017334854810814e-1, 2, 0, 4, 0),
    (-5.6443027855889856e-1, 2, 0, 3, 1), (-1.6091206979341728e0, 2, 0, 2, 2),
    (-2.4623339524089656e0, 2, 0, 1, 3), (-1.6707157626697120e0, 2, 0, 0, 4),
    (-3.2771819750467199e0, 1, 5, 0, 0), (-6.5831703615139023e-1, 1, 3, 2, 0),
    (-6.1109646323834843e0, 1, 3, 1, 1), (-7.3380945672001685e0, 1, 3, 0, 2),
    (-1.8774424112239909e-1, 1, 1, 4, 0), (-1.0570482388082987e0, 1, 1, 3, 1),
    (-3.6262703950516264e0, 1, 1, 2, 2), (-6.1600785219363594e0, 1, 1, 1, 3),
    (-4.0619119716320187e0, 1, 1, 0, 4), (-1.2962091387801093e0, 0, 6, 0, 0),
    (-6.0253186540222901e-1, 0, 4, 2, 0), (-4.3130729937971006e0, 0, 4, 1, 1),
    (-5.0726955487757852e0, 0, 4, 0, 2), (-3.7694653469144916e-1, 0, 2, 4, 0),
    (-1.8736854171280113e0, 0, 2, 3, 1), (-5.8658678966225395e0, 0, 2, 2, 2),
    (-9.4014451177163672e0, 0, 2, 1, 3), (-6.2640076184402940e0, 0, 2, 0, 4),
    (-6.1464575048410168e-2, 0, 0, 6, 0), (-3.5591582332419240e-1, 0, 0, 5, 1),
    (-1.3743527471116275e0, 0, 0, 4, 2), (-3.3335872837233516e0, 0, 0, 3, 3),
    (-5.2949133058695930e0, 0, 0, 2, 4), (-5.0893561220459285e0, 0, 0, 1, 5),
    (-2.4875190197883796e0, 0, 0, 0, 6)]

/-- **LG00's secular Sun–Jupiter–Saturn Hamiltonian (11)** in its variables `(ξ, η)` (LG00 eq. (11):
`ξ` the momenta, `η` the coordinates of the two planets' secular (Poincaré-type) variables). -/
def lg00H11 (ξ η : Fin 2 → ℝ) : ℝ :=
  (lg00H11Table.map fun t => (t.1 : ℝ) * ξ 0 ^ t.2.1 * ξ 1 ^ t.2.2.1 * η 0 ^ t.2.2.2.1 *
    η 1 ^ t.2.2.2.2).sum

/-! ### The certificate's chart -/

/-- The time scale `κ` (the certificate's flow is LG00's at time scale `2πκ`). -/
def lg00Kappa : ℚ := 160000

/-- The action scale `ℓ`. -/
def lg00Ell : ℚ := (3 / 1000 : ℚ)

/-- The reference actions `I_c = (s₁², s₂²)`, `s = (253/10000, 91141/5000000)`. -/
def lg00Ic : Fin 2 → ℚ := ![(64009 / 100000000 : ℚ), (8306681881 / 25000000000000 : ℚ)]

/-- The normal-mode matrix `Q` (rational: the double-precision diagonalization of the quadratic part
of (11), exactly; any invertible `Q` gives a symplectic change of variables). -/
def lg00Q : Fin 2 → Fin 2 → ℚ :=
  ![![(7929151814316305 / 9007199254740992 : ℚ), (1101672064983345 / 2251799813685248 : ℚ)],
    ![(-1080797562178723 / 2251799813685248 : ℚ), (3980653835184525 / 4503599627370496 : ℚ)]]

/-- `Q⁻ᵀ` (exact). -/
def lg00QinvT : Fin 2 → Fin 2 → ℚ :=
  ![![(2390302817177061678599026769920 / 2739245629110248400294377208507 : ℚ),
    (19469917993164149534933156626432 / 41088684436653726004415658127605 : ℚ)],
    ![(-1323063973691593972426769170432 / 2739245629110248400294377208507 : ℚ),
    (7141945031263800697723033747456 / 8217736887330745200883131625521 : ℚ)]]

/-- The actions `I = I_c + ℓ a` of the certificate's action coordinates `a`. -/
def lg00Act (a : Fin 2 → ℝ) (j : Fin 2) : ℝ := (lg00Ic j : ℝ) + (lg00Ell : ℝ) * a j

/-- The total formula helper `X_j = √(2 I_j) cos 2πθ_j` (LG00 eq. (14)), defined for every real `a`.
It is LG00's normal-mode coordinate only where `I_j > 0` (`Real.sqrt` is `0` on negatives); the
source chart is `lg00Chart` on `lg00PositivePhase`. -/
def lg00X (θ a : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  Real.sqrt (2 * lg00Act a j) * Real.cos (2 * Real.pi * θ j)

/-- The total formula helper `Y_j = √(2 I_j) sin 2πθ_j` (LG00 eq. (14)), defined for every real `a`.
It is LG00's normal-mode coordinate only where `I_j > 0`; the source chart is `lg00Chart` on
`lg00PositivePhase`. -/
def lg00Y (θ a : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  Real.sqrt (2 * lg00Act a j) * Real.sin (2 * Real.pi * θ j)

/-- The total formula helper of the chart `Ψ`, momenta: `ξ = Q⁻ᵀ X` (the chart only on
`lg00PositivePhase`). -/
def lg00Xi (θ a : Fin 2 → ℝ) (i : Fin 2) : ℝ := ∑ k, (lg00QinvT i k : ℝ) * lg00X θ a k

/-- The total formula helper of the chart `Ψ`, coordinates: `η = Q Y` (the chart only on
`lg00PositivePhase`). -/
def lg00Eta (θ a : Fin 2 → ℝ) (i : Fin 2) : ℝ := ∑ k, (lg00Q i k : ℝ) * lg00Y θ a k

/-- The positive-action phase space: the points `(θ, a)` whose actions `I_j = I_c,j + ℓ a_j` are
both positive, the domain of the action–angle chart (LG00 eq. (14)). -/
def lg00PositivePhase : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  {z | ∀ j, 0 < lg00Act z.2 j}

/-- **The source chart** `Ψ : (θ, a) ↦ (ξ, η)`, restricted to its positive-action domain
`lg00PositivePhase`. -/
def lg00Chart (z : lg00PositivePhase) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (lg00Xi z.val.1 z.val.2, lg00Eta z.val.1 z.val.2)

/-! ### The frequency -/

/-- The reference frequency of `T′`, `ω* = (κ ω₂ / s₀) (r′, 1)`, on LG00's frequency direction
`Γ′`: `r′ = rP` is LG00's frequency ratio (eq. (51), `rP_eq_moebius`),
`ω₂ = −0.000259234375151694060` rad/yr the centre of LG00's `ω₂` segment `Γ′` (eq. (51),
Sect. 4.3), `s₀ = 1 + 10⁻⁶` the reference scalar (the certificate's own scalar `lg00Cert.params.s`
is `s₀ λ*`, not `s₀`). A torus at frequency `s∞ ω*` (certificate clock) has the physical angular
frequency `(s∞ / s₀) ω₂ (r′, 1)` rad/yr; `ω*` itself is offset by `1/s₀` and is not a point of
`Γ′`. -/
def lg00OmegaStar : Fin 2 → ℝ :=
  fun i => ((-12961718757584703 / 312500312500000 : ℚ) : ℝ) * ![rP, 1] i

/-- The reference frequency of `T″`, `ω*″ = (κ ω₂″ / s₀) (r″, 1)`, on LG00's frequency direction
`Γ″`: `r″ = rPP` is LG00's ratio of `Γ″` (eq. (51)), `ω₂″ = −0.00025790797112834715` rad/yr the
centre of LG00's `ω₂` segment `Γ″` (eq. (51), Sect. 4.3), `s₀ = 1 + 10⁻⁶` as for `lg00OmegaStar`. A
torus at frequency `s∞ ω*″` has the physical angular frequency `(s∞ / s₀) ω₂″ (r″, 1)` rad/yr. -/
def lg00OmegaStarPP : Fin 2 → ℝ :=
  fun i => ((-5158159422566943 / 125000125000000 : ℚ) : ℝ) * ![rPP, 1] i

/-! ### The certified torus with its witnesses named -/

section TorusWith

open KAM.Torus KAM.Certificate

variable {α : Type} [CertArith α]

/-- The certified torus with its witnesses `K∞`, `s∞` named: the body of the landed
`CertifiedTorus` (`KAM/Certificate/Defs.lean`) verbatim at `n = 2`, so that
`lg00_certifiedTorus_iff` is `Iff.rfl`. A window clause on `s∞` can then be attached to the same
witness. -/
def lg00TorusWith (c : TorusCertificate 2 α) (ωstar : Fin 2 → ℝ)
    (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ) : Prop :=
  1 < sinf ∧ sinf < c.params.σω ∧ DifferentiableOn ℂ Kinf (complexStrip 2 c.params.rhoInf) ∧
    IsPrimaryOnStrip Kinf c.params.rhoInf ∧ IsRealOnReals Kinf ∧
    (∀ θ ∈ complexStrip 2 c.params.rhoInf, invarianceError c.H Kinf (sinf • ωstar) θ = 0) ∧
    (∀ θ ∈ complexStrip 2 c.params.rhoInf, c.H (Kinf θ) = ((c.params.E0 : ℝ) : ℂ)) ∧
    (∀ θ ∈ complexStrip 2 c.params.rhoInf, Metric.ball (Kinf θ) ((c.params.μ : ℝ) / 2) ⊆ c.D) ∧
    (∀ θ ∈ complexStrip 2 c.params.rhoInf,
      ‖fderiv ℂ Kinf θ‖ ≤ (c.params.σK : ℝ) - (c.params.μ : ℝ) / 2) ∧
    (∀ θ ∈ complexStrip 2 c.params.rhoInf, ‖Kinf θ - c.K θ‖ ≤ c.params.disp) ∧
    ‖sinf • ωstar - (c.params.s : ℝ) • ωstar‖ ≤ c.params.disp

/-- `lg00TorusWith` is the landed `CertifiedTorus` with its witnesses named. -/
theorem lg00_certifiedTorus_iff (c : TorusCertificate 2 α) (ωstar : Fin 2 → ℝ) :
    CertifiedTorus c ωstar ↔ ∃ Kinf sinf, lg00TorusWith c ωstar Kinf sinf :=
  Iff.rfl

end TorusWith

end LG00
