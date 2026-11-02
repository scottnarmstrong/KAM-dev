# LG00-CONF: design of the confinement theorem (LG00 Theorem 1 for the model (11))

1 November 2026. Brief `/home/scott/kam-tools/briefs/LG00-CONF.md`. Branch `lg00-conf` (moving to `lg00-app`).
The Lean code lives in the separate package `applications/lg00/` (D51), modules `LG00.Confinement.*`.

## 0. Summary

- **Target.** The solution of Hamilton's equations of LG00's (11), started at the Table 3 point (p. 8), exists for
  all time and stays between two certified KAM tori `T′` and `T″` of the same energy (LG00 §4.3, last step on
  p. 23: "a trajectory cannot cross an invariant torus").
- **Route.** Everything happens in the certificate's chart `(θ, a)` (period-1 angles, actions `I = I_c + ℓ a`).
  - The orbit is built there, for the chart field `V = X_{Hc}`, `Hc = lg00Hc = (κ/ℓ) H₁₁∘Ψ`.
  - LG00-PHYS's `lg00_transport` then carries it to physical time `τ = 2πκ t`.
  - **Barrier.** Each torus is a graph `a₁ = G(φ)` over the angles φ. The barrier is `g(θ, a) = a₁ − G(θ)`.
  - **Non-crossing.** On the energy level inside an action box `B`, `g = 0` only on the torus, because `a₂` is
    fixed by the energy (`∂Hc/∂a₂ < 0` on `B`). An orbit touching the torus is a torus orbit, by uniqueness, which
    the initial point is not.
  - **Confinement.** The set of times where the orbit is strictly between the tori and inside `B` is open and
    closed. Closedness uses that the faces `a₂ = α₂, β₂` are off the energy level between the tori.
  - **Global existence.** The orbit is that of the field clamped to `B`, which is globally Lipschitz and bounded.
    Since the orbit never leaves `B`, it is an orbit of `V`.
- **No compactness is used.** The argument runs on the universal cover `ℝ² × ℝ²`; the periodicity of `V` is used
  only to make it Lipschitz on `ℝ² × B`.
- **The graph property** comes from kamx-adapt's adapter (V2-ADAPT, core `KAM/Application/`). The confinement lemma
  takes the continuous inverse `Θ` of the angle map `θ ↦ θ + u(θ)` as data. The input `‖Du∞‖ < 1` on the true
  torus comes from a Cauchy estimate on `K∞ − K` (`KAM.norm_fderiv_le_of_mem_complexStrip`, core) and a derivative
  bound on the emitted torus `K` (fact TF4 below).
- **The certificate-side facts** (§4) are 7 Lean facts per torus, 3 common Lean facts, and rational inequalities.
  - Every rational inequality is a `decide`/`norm_num` check on the certificates' parameters and a few rational
    constants chosen by LG00-T2.
  - The torus ranges in `a` come for free from the domain clause of `CertifiedTorus` (`centre ± (radius − μ/2)`).
- **Numbers** (double-precision estimate, the existing `T′` torus `lg00_torus_N128.npz`, in `a`-units):
  - initial point `a₀,₁ = 0.0025060`;
  - emitted `T′` at the initial angle `A₁(φ₀) = −0.0032755`;
  - crude localization error `Λ·Ū = 0.104 × 0.01825 = 0.0019`, which leaves a **margin of 0.0039**;
  - `‖Du‖ = 0.255`.

  LG00 report the same gap: the initial point is at `P′₁ ∈ [1, 2.1]·10⁻⁵` in their Kolmogorov coordinates, and we
  find `1.56·10⁻⁵` in `I₁`.

## 1. Data of the initial point (exact)

Table 3 (p. 8, checked against the page image):
- `ξ₁ = 0.013902710681323937`, `η₁ = −0.033461832907706032`;
- `ξ₂ = 0.021222294541265476`, `η₂ = 0.013936304647086138`.

In Lean (`LG00.Confinement.InitialPoint`, all ℚ, all exact):

| Lean | Meaning | Value (rounded) |
|---|---|---|
| `lg00Table3 : (Fin 2 → ℝ) × (Fin 2 → ℝ)` | `(ξ, η)` of Table 3 | — |
| `lg00EStarQ : ℚ` | `H₁₁(Table 3)`, the ℚ evaluation of the table (122/128-digit numerator/denominator) | `−1.6986715764625·10⁻⁷`, inside LG00 (52) |
| `lg00X0Q`, `lg00Y0Q : Fin 2 → ℚ` | `X₀ = Qᵀξ`, `Y₀ = Q⁻¹η = (lg00QinvT)ᵀ η` | — |
| `lg00I0Q j` | `(X₀ⱼ² + Y₀ⱼ²)/2` | `(6.4760805·10⁻⁴, 3.3366036·10⁻⁴)` |
| `lg00A0Q j` | `(I₀ⱼ − I_c,j)/ℓ`, the chart actions of the initial point | `(0.0025060153, 0.0004643604)` |
| `lg00IsInitAngle θ` | `∀ j, lg00X θ a₀ j = X₀ⱼ ∧ lg00Y θ a₀ j = Y₀ⱼ` (θ is an angle of the initial point) | `θ₀ ≈ (−0.24092, −0.02315)` |

The module's lemmas:
- `lg00H11_table3 : lg00H11 lg00Table3.1 lg00Table3.2 = lg00EStarQ`;
- `exists_isInitAngle` (via `Complex.arg`);
- `lg00Psi_of_isInitAngle : lg00IsInitAngle θ → lg00Psi (θ, a₀) = lg00Table3` (uses `Q⁻ᵀQᵀ = 1`, LG00-PHYS);
- `lg00NormalAction_lg00Psi`: on `lg00PositivePhase` the normal-mode action of `Ψ(θ, a)` is `I_c + ℓ a`.

Here
```lean
def lg00NormalAction (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (j : Fin 2) : ℝ :=
  ((∑ k, (lg00Q k j : ℝ) * z.1 k) ^ 2 + (∑ k, (lg00QinvT k j : ℝ) * z.2 k) ^ 2) / 2
```
is `I_j = (X_j² + Y_j²)/2` with `X = Qᵀξ`, `Y = Q⁻¹η`: the action of LG00's j-th normal mode (eq. (14)).

## 2. The general lemmas (pure mathematics; now core `KAM/Application/Confinement/`)

Since LG00-CONF-SWITCH, §2.1–2.3 live in the core (`KAM.Application.Confinement.*`, namespace
`KAM.Application.Confinement`); `twoTorus_confinement` there has no `Continuous H` hypothesis and also states
uniqueness of the global solution.

`Phase := (Fin 2 → ℝ) × (Fin 2 → ℝ)`, points `(θ, a)`; `boxSet α β := {p | p.2 ∈ Set.Icc α β}`.

### 2.1 ODE (`GlobalODE.lean`, Mathlib only)

```lean
/-- Global solutions of a bounded globally Lipschitz autonomous field. -/
theorem exists_global_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : E → E} {K : ℝ≥0} (hW : LipschitzWith K W) {C : ℝ} (hC : ∀ x, ‖W x‖ ≤ C) (x₀ : E) :
    ∃ z : ℝ → E, z 0 = x₀ ∧ ∀ t, HasDerivAt z (W (z t)) t
```

- **Existence.** Picard–Lindelöf (`IsPicardLindelof.of_time_independent`,
  `exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) on `[−n−1, n+1]`, with ball radius `C(n+1)`. The pieces are glued
  by `ODE_solution_unique_of_mem_Icc`.
- **Uniqueness.** Mathlib's `ODE_solution_unique_univ`.
- **The clamp.** `clampBox α β a j = max (α j) (min (β j) (a j))` is 1-Lipschitz in the sup norm and the identity on
  `Icc α β`.

### 2.2 Lipschitz bound of a periodic C¹ field (`Periodic.lean`, Mathlib only)

```lean
theorem exists_lipschitzOnWith_of_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Phase → F} {α β : Fin 2 → ℝ} {U : Set Phase} (hU : IsOpen U) (hBU : boxSet α β ⊆ U)
    (hV : ∀ p ∈ U, ContDiffAt ℝ 1 V p)
    (hper : ∀ p : Phase, ∀ k : Fin 2 → ℤ, V (p.1 + fun j => (k j : ℝ), p.2) = V p) :
    ∃ K : ℝ≥0, ∃ C : ℝ, LipschitzOnWith K V (boxSet α β) ∧ ∀ p ∈ boxSet α β, ‖V p‖ ≤ C
```

The proof bounds `V` and `fderiv V` on the compact `[0,1]² × B`, uses periodicity for the rest of `ℝ² × B`, and
applies the mean value inequality on the convex `ℝ² × B`.

### 2.3 The two-torus confinement theorem (`TwoTorus.lean`, Mathlib only)

```lean
/-- A torus that is a graph over the angles: `k`, with a continuous two-sided inverse `Θ` of its angle map,
carrying the linear flow of frequency `ν` for the field `V`, on the energy level `H = E`, with actions in
`[lo, hi]`. -/
structure GraphTorus (V : Phase → Phase) (H : Phase → ℝ) (E : ℝ) (lo hi : Fin 2 → ℝ) where
  k : (Fin 2 → ℝ) → Phase
  Θ : (Fin 2 → ℝ) → Fin 2 → ℝ
  ν : Fin 2 → ℝ
  continuous_k : Continuous k
  continuous_Θ : Continuous Θ
  angle_Θ : ∀ φ, (k (Θ φ)).1 = φ
  Θ_angle : ∀ θ, Θ (k θ).1 = θ
  hasDerivAt_orbit : ∀ θ t, HasDerivAt (fun s : ℝ => k (θ + s • ν)) (V (k (θ + t • ν))) t
  energy : ∀ θ, H (k θ) = E
  mem_Icc : ∀ θ, (k θ).2 ∈ Set.Icc lo hi

/-- The torus's `a₁` over the angle `φ`. -/
def GraphTorus.graph₁ (T : GraphTorus V H E lo hi) (φ : Fin 2 → ℝ) : ℝ := (T.k (T.Θ φ)).2 0

theorem twoTorus_confinement {V : Phase → Phase} {H : Phase → ℝ} {E : ℝ}
    {α β lo₁ hi₁ lo₂ hi₂ : Fin 2 → ℝ} {K : ℝ≥0} {C m : ℝ}
    (T₁ : GraphTorus V H E lo₁ hi₁) (T₂ : GraphTorus V H E lo₂ hi₂)
    (hV : LipschitzOnWith K V (boxSet α β)) (hVC : ∀ p ∈ boxSet α β, ‖V p‖ ≤ C)
    (hH : Continuous H) (hHd : ∀ p ∈ boxSet α β, DifferentiableAt ℝ H p)
    (hHV : ∀ p ∈ boxSet α β, fderiv ℝ H p (V p) = 0)
    (hm : 0 < m) (hHm : ∀ p ∈ boxSet α β, fderiv ℝ H p (0, Pi.single 1 1) ≤ -m)
    (hlo₁ : α ≤ lo₁) (hhi₁ : hi₁ ≤ β) (hlo₂ : α ≤ lo₂) (hhi₂ : hi₂ ≤ β)
    (hα₀ : α 0 < lo₁ 0) (hβ₀ : hi₂ 0 < β 0)
    (hface : ∀ θ a, lo₁ 0 ≤ a 0 → a 0 ≤ hi₂ 0 →
      (a 1 = β 1 → H (θ, a) < E) ∧ (a 1 = α 1 → E < H (θ, a)))
    {w₀ : Phase} (hw₀ : w₀ ∈ boxSet α β) (hw₀E : H w₀ = E)
    (hw₀₁ : T₁.graph₁ w₀.1 < w₀.2 0) (hw₀₂ : w₀.2 0 < T₂.graph₁ w₀.1) :
    ∃ w : ℝ → Phase, w 0 = w₀ ∧ ∀ t, HasDerivAt w (V (w t)) t ∧
      (∀ j, α j < (w t).2 j ∧ (w t).2 j < β j) ∧ H (w t) = E ∧
      T₁.graph₁ (w t).1 < (w t).2 0 ∧ (w t).2 0 < T₂.graph₁ (w t).1
```

The proof uses:
- the clamped field `W p = V (p.1, clampBox α β p.2)`, globally `K`-Lipschitz and bounded by `C`;
- §2.1 for `w`;
- the set `S = {t | w t ∈ O, H (w t) = E, g₁ (w t) > 0, g₂ (w t) > 0}`, with `O = ℝ² × (α, β)`,
  `g₁ = a₁ − graph₁ T₁`, `g₂ = graph₁ T₂ − a₁` (continuous).

The steps:
- **`0 ∈ S`.** See "Closed" for `w₀ ∈ O`.
- **Open.** `O` is open and the `gᵢ` are continuous. `H ∘ w` is constant near `t`: `(H ∘ w)′ = DH(V) = 0` on `O`,
  via `IsOpen.is_const_of_deriv_eq_zero`.
- **Closed.** The closed set `{p ∈ ℝ² × B | H p = E, g₁ p ≥ 0, g₂ p ≥ 0}` contains `w (closure S)`, and it lies in
  `O`:
  - `a₁ ∈ [lo₁ 0, hi₂ 0] ⊂ (α₀, β₀)`;
  - `a₂ ≠ α₁, β₁` by `hface`.
- **No touching.** If `w t ∈ O`, `H = E` and `g₁ = 0`, then `w t = T₁.k (T₁.Θ (w t).1)`, because `a₂` is unique on
  the fibre: `s ↦ H (θ, (a₁, s))` is strictly antitone on `[α₁, β₁]` (`strictAntiOn_of_deriv_neg`, from `hHm`). The
  torus orbit through `w t` solves `W` (it stays in `ℝ² × B`), so `w` equals it (`ODE_solution_unique_univ`). Hence
  `w 0` is on `T₁` and `g₁ (w 0) = 0`, a contradiction.
- `ℝ` is connected; `W = V` on `ℝ² × B`.

```lean
/-- The faces from a cone condition: `|∂_{a₁} H| ≤ M`, `∂_{a₂} H ≤ −m` on `ℝ² × B`, and the reference torus `T₁`. -/
theorem face_of_cone {V H E α β lo₁ hi₁ lo₂ hi₂ m M Wd} (T₁ : GraphTorus V H E lo₁ hi₁)
    (hHd : ∀ p ∈ boxSet α β, DifferentiableAt ℝ H p)
    (hHm : ∀ p ∈ boxSet α β, fderiv ℝ H p (0, Pi.single 1 1) ≤ -m)
    (hHM : ∀ p ∈ boxSet α β, |fderiv ℝ H p (0, Pi.single 0 1)| ≤ M)
    (hlo₁ : α ≤ lo₁) (hhi₁ : hi₁ ≤ β) (hα₀ : α 0 ≤ lo₁ 0) (hβ₀ : hi₂ 0 ≤ β 0)
    (hW₁ : hi₁ 0 - lo₁ 0 ≤ Wd) (hW₂ : hi₂ 0 - lo₁ 0 ≤ Wd)
    (hup : M * Wd < m * (β 1 - hi₁ 1)) (hdn : M * Wd < m * (lo₁ 1 - α 1)) :
    ∀ θ a, lo₁ 0 ≤ a 0 → a 0 ≤ hi₂ 0 → (a 1 = β 1 → H (θ, a) < E) ∧ (a 1 = α 1 → E < H (θ, a))
```

The face estimate uses the `T₁` point `q` over θ. Going from `q.2` along `a₁` to `a₀`, then along `a₂` to `β₁`
gives `H(θ, a) − E ≤ M·Wd − m(β₁ − q₂) < 0`.

### 2.4 From a certified torus to a `GraphTorus` (kamx-adapt's adapter + `Localize.lean`)

- **Graph and dynamics: kamx-adapt's adapter** (`KAM.Application`, core; not duplicated here). From
  `CertifiedTorusAt c ω K∞ s∞` (= `lg00TorusWith`), `checkStatic c = true`, `IsRealHolo c.D c.H`, `AngleNearId c λ`
  and `λ + disp/ρ∞ < 1`:
  - `CertifiedTorusAt.isRealModelTorus` gives `k = realRestriction K∞`: analytic, flow of `X_{realHam c.H}` at
    `s∞ ω`, energy `E₀`; `.congr` moves it to `lg00Hc` on `lg00PositivePhase`;
  - `CertifiedTorusAt.isAngleGraph` gives `IsAngleGraph k (λ + disp/ρ∞)`. The `GraphTorus` takes
    `Θ = invFun (torusAngle k)` (analytic, two-sided inverse).
- **Localization (`Localize.lean`, mine).** Uses the adapter's Cauchy bound at real points
  (`norm_fderiv_sub_le_of_real`, `d/ρ`) and the TF5 bound on the emitted `a₁`-row, giving `A∞,₁` Lipschitz with
  constant `Λ + disp/ρ∞`. Then `|G∞(φ₀) − Re A₁(φ₀)| ≤ (Λ + disp/ρ∞)(Ū + disp) + disp`, because
  `‖Θ φ₀ − φ₀‖ = ‖u∞(Θ φ₀)‖ ≤ Ū + disp` (`abs_act₁_sub_ref_of_angle`).

## 3. The LG00 instance and the final theorem

**The two certified-torus statements (hypotheses until LG00-T2 lands them).** For a certificate `c` (any
`[CertArith α]`), a reference frequency `ω` and a window predicate `P : ℝ → Prop` (eq. (51) for `Γ′`, resp. `Γ″`):

```lean
∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ), lg00TorusWith c ω Kinf sinf ∧ P sinf
```

This is the last conjunct of LG00-T2's `lg00_kamTorus`. The delivered theorems have three conjuncts: the
Hamiltonian identity, the energy pin `lg00Cert.params.E0 = κ/ℓ · E*`, and this one. The instance receives conjuncts 1
and 3 through `LG00.X.lg00_kamTorusStatement` (§7).

As implemented (`LG00/Confinement/Instance.lean`; `′`/`″` are not Lean identifiers, so `c₁, c₂` are the
certificates of `T′, T″`):

```lean
theorem lg00_confinement_of {α₁ α₂ : Type} [CertArith α₁] [LawfulCertArith α₁] [CertArith α₂]
    [LawfulCertArith α₂] {c₁ : TorusCertificate 2 α₁} {c₂ : TorusCertificate 2 α₂}
    {ω₁ ω₂ : Fin 2 → ℝ} {P₁ P₂ : ℝ → Prop}
    (hT₁ : ∃ Kinf sinf, lg00TorusWith c₁ ω₁ Kinf sinf ∧ P₁ sinf)
    (hT₂ : ∃ Kinf sinf, lg00TorusWith c₂ ω₂ Kinf sinf ∧ P₂ sinf)
    (hF : LG00ConfFacts c₁ c₂) :
    ∃ z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      z 0 = lg00Table3 ∧ (∀ t, HasDerivAt z (lg00H11Field (z t)) t) ∧
      (∀ (a b : ℝ) (z' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)), a < 0 → 0 < b → z' 0 = lg00Table3 →
        (∀ t ∈ Set.Ioo a b, HasDerivAt z' (lg00H11Field (z' t)) t) →
          ∀ t ∈ Set.Ioo a b, z' t = z t) ∧
      (∀ t, lg00H11 (z t).1 (z t).2 = lg00H11 lg00Table3.1 lg00Table3.2) ∧
      (∀ t j, ((lg00Ic j + lg00Ell * hF.boxLo j : ℚ) : ℝ) < lg00NormalAction (z t) j ∧
        lg00NormalAction (z t) j < ((lg00Ic j + lg00Ell * hF.boxHi j : ℚ) : ℝ)) ∧
      ∃ (K₁ K₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (s₁ s₂ : ℝ),
        lg00TorusWith c₁ ω₁ K₁ s₁ ∧ P₁ s₁ ∧ lg00TorusWith c₂ ω₂ K₂ s₂ ∧ P₂ s₂ ∧
        ∀ t, ∃ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), p ∈ lg00PositivePhase ∧ lg00Psi p = z t ∧
          ∃ θ₁ θ₂ : Fin 2 → ℝ,
            (realRestriction K₁ θ₁).1 = p.1 ∧ (realRestriction K₂ θ₂).1 = p.1 ∧
            (realRestriction K₁ θ₁).2 0 < p.2 0 ∧ p.2 0 < (realRestriction K₂ θ₂).2 0
```

**Reading.**
- `z` is a global solution of Hamilton's equations of (11) (LG00's orientation, years) from the Table 3 point. It
  keeps the energy `E* = H₁₁(Table 3)`.
- Both normal-mode actions stay in explicit open intervals for all time.
- At every time, the orbit's chart lift `p = (φ, a)` has the same angle as a point of `T′` and a point of `T″`. Its
  action `a₁` lies strictly between theirs: the orbit is between the two tori on the energy surface. Both tori are
  on the level `E*`, by fact TF2 and their energy clause.
- `T′` lies below the orbit and `T″` above it in `a₁` (the double-precision numbers and LG00's signs on p. 23). If
  LG00-T2 finds the opposite order, the instance swaps the two roles.

**The final theorem**, once LG00-T2 lands its two theorems and the facts: `LG00.lg00_confinement`. It has the same
conclusion with `c′, c″, ω′, ω″` and the eq. (51) windows fixed, and no hypotheses.

**"The" solution (added; interval form in the port).** Every solution through the Table 3 point on an open
interval around `0` is the restriction of `z` (`lg00_solution_unique_Ioo`). The proof: `lg00H11Field` is analytic, hence locally Lipschitz, so local uniqueness
(`ODE_solution_unique_of_eventually`) holds, and the set of times where the two solutions agree is clopen.

**Instance proof.**
- **Transport to physical time.** `z τ = lg00Psi (w (τ / (2πκ)))`, with `w` from `twoTorus_confinement` at
  `V = hamiltonianVectorField lg00Hc`, `H = lg00Hc`, `E = E0`, `w₀ = (θ₀, a₀)` (`lg00IsInitAngle θ₀`). The chain
  rule and `lg00_transport` give the physical equation.
- **The tori.** `k = realRestriction K∞`, with orbit and energy from the invariance and energy clauses, exactly as
  in `lg00_physical_orbits`, using TF1 (`c.H = lg00Cert.H`).
- **The box hypotheses.** `hV`, `hVC` come from §2.2: `lg00Hc` is analytic on the open `lg00PositivePhase ⊇ ℝ² × B`
  (CF1) and `ℤ²`-periodic (`lg00Psi_add_int`). `hHV` is the antisymmetry of `X_H`.

## 4. Certificate-side facts for LG00-T2

**Revision 3 (2026-11-01, the package port):** TF1 is the Hamiltonian identity `IsLG00Ham c.H` (conjunct 1 of the
certified-torus statement) instead of `c.ham = lg00Ham`: the package has no `lg00Ham` yet, and the identity is all the
proofs use. The CF2/CF3 bridges take any `h` with `IsLG00Ham h`.

**Revision 2 (2026-11-01, after kamx-adapt's graph adapter):**
- TF3 is now `checkStatic` plus `IsRealHolo`; holomorphy of `c.K` is free (`CertEmbedding.differentiable_eval`).
- TF4 is the adapter's `AngleNearId c λ`.
- TF5 takes the same directional form.
- `corr c = disp/ρ∞`, the adapter's sharper Cauchy constant.

Names are the fields of `LG00ConfFacts c′ c″` (one structure, so the final theorem lists them once). All rational
constants are ℚ fields chosen by LG00-T2.

**Notation.**
- `ι = realInclusion 2`.
- `ρ∞, disp, μ` are `c.params.rhoInf, .disp, .μ`.
- `corr c := c.params.disp / c.params.rhoInf` is the Cauchy transfer at real points, as in the adapter's margin.
- The torus ranges are free from the domain clause:
  `lo c j := c.centre.getD j 0 − c.radius.getD j 0 + μ/2` and `hi c j := c.centre.getD j 0 + c.radius.getD j 0 − μ/2`.

### Per torus (`c = c′`, the lower torus; `c = c″`, the upper torus)

| Name | Lean statement | Data used | How (suggested) |
|---|---|---|---|
| TF1 `ham` | `IsLG00Ham c.H`: `∀ θ a, (∀ j, 0 < lg00Act a j) → c.H (ι θ, ι a) = ((κ/ℓ) H₁₁(ξ(θ,a), η(θ,a)) : ℂ)` (revision 3: conjunct 1 of the certified-torus statement; one chart for both tori) | the Hamiltonian expression | `lg00_ham_identity` (for `c.ham = lg00Ham`) |
| TF2 `energy` | `c.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ` (exact, in ℚ) | `E0` | `decide +kernel` / `norm_num` |
| TF3 `static`, `holo` | `checkStatic c = true` and `KAM.Application.IsRealHolo c.D c.H` | parameters; the ball pass | sub-checks of the kernel check; `isRealHolo_of_checkHamBounds` |
| TF4 `angle` | `KAM.Application.AngleNearId c λ`, i.e. `0 ≤ λ ∧ ∀ x v, ‖(fderiv ℂ c.K (ι x) (ι v)).1 − ι v‖ ≤ λ * ‖v‖` | angle models | kamx-adapt's `GraphCheck` (row sums of `∂ⱼUᵢ` strip models) |
| TF5 `act` | `0 ≤ Λ ∧ ∀ x v, ‖(fderiv ℂ c.K (ι x) (ι v)).2 0‖ ≤ Λ * ‖v‖` | action model of `a₁` | the same checker on row `a₁` (row 2 of `dkRowUp`) |
| TF6 `supU` | `∀ x, ‖(c.K (ι x)).1 - ι x‖ ≤ Ū` | angle models | `supBound` of `angleModel` |
| TF7 `sep` | lower: `∀ θ, lg00IsInitAngle θ → ((c.K (ι θ)).2 0).re ≤ Â`; upper: `Ǎ ≤ ((c.K (ι θ)).2 0).re` | action model of `a₁` at the initial angle | see below |

Rational inequalities (ℚ, `decide`/`norm_num`):

| Name | Inequality | Estimate for the existing `T′` |
|---|---|---|
| TR1 | `λ + corr c < 1` (the adapter's margin) | `0.255 + 1.7·10⁻⁵ < 1` |
| TR2 (lower) | `Â + (Λ + corr c)·(Ū + disp) + disp < lg00A0Q 0` | `−0.003276 + 0.0019 < 0.002506` |
| TR2 (upper) | `lg00A0Q 0 < Ǎ − (Λ + corr c)·(Ū + disp) − disp` | LG00: gap ≈ `1.6·10⁻⁵` in `I₁` ≈ `0.005` in `a₁` |

**TF7 in practice.** At an initial angle, `cos 2πθⱼ = X₀ⱼ/ρⱼ` and `sin 2πθⱼ = Y₀ⱼ/ρⱼ`, with `ρⱼ = √(X₀ⱼ² + Y₀ⱼ²)`
and `X₀, Y₀` rational.
- The emitted `a₁` at θ₀ is therefore `r₀₀ + r₁₀/ρ₁ + r₀₁/ρ₂ + r₁₁/(ρ₁ρ₂)`, with exact rationals `r` (grouping
  the modes by the parity of `kⱼ`) and rational enclosures of `1/ρⱼ`.
- `lg00IsInitAngle θ` unfolds to `√(2 I₀ⱼ) cos 2πθⱼ = X₀ⱼ` and `√(2 I₀ⱼ) sin 2πθⱼ = Y₀ⱼ`.
- If evaluating at θ₀ is awkward, a rational point `q` and `|θ₀ − q|` with TF5 also work. Tell me and I add the
  variant.

### Common

| Name | Lean statement | How (suggested) |
|---|---|---|
| CF1 `pos` | `∀ j, 0 < lg00Ic j + lg00Ell * α j` (the box `B = [α, β]` lies in positive actions) | `norm_num` |
| CF2 `der₂` | `∀ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), p.2 ∈ Set.Icc (↑α) (↑β) → fderiv ℝ lg00Hc p (0, Pi.single 1 1) ≤ -m`, with `0 < m` | ball pass of `lg00Ham.jet` on the polydisc over `B` (`d1` slot of `a₂`, `Re c + r ≤ −m`); I supply the real/complex bridge `lg00_der_of_complex` (from `lg00_hamField_real`), so a complex statement on the polydisc is enough |
| CF3 `der₁` | `∀ p, p.2 ∈ Set.Icc (↑α) (↑β) → \|fderiv ℝ lg00Hc p (0, Pi.single 0 1)\| ≤ M` | the same pass, `d1` slot of `a₁` |

Rational inequalities (ℚ):
- **RB1, the tori in the box:** `α j ≤ lo c j` and `hi c j ≤ β j` for both tori and `j = 0, 1`.
- **RB2, strict in `a₁`:** `α 0 < lo c′ 0` and `hi c″ 0 < β 0`.
- **RB3, the cone:** with `Wd := max (hi c″ 0) (hi c′ 0) − lo c′ 0`, both `M·Wd < m·(β 1 − hi c′ 1)` and
  `M·Wd < m·(lo c′ 1 − α 1)`.
- **RB4, the initial point:** `α j ≤ lg00A0Q j ≤ β j`.

**Feasibility** (double-precision estimates):
- `∂Hc/∂a ≈ κω = (−23.3, −41.5)`, so `M/m ≈ 0.6`–`0.7` after the variation over `B`.
- With the current domain radii (`0.0106`, `0.0121`), `Wd ≈ 0.03`; the box then needs `a₂`-margins of about `0.02`
  beyond `hi c′ 1`, `lo c′ 1`.
- `B ≈ [−0.012, 0.02] × [−0.03, 0.035]` in `a`. In `I₂` that is ±10⁻⁴ around `3.3·10⁻⁴`, still positive.
- Shrinking the radii toward `sup|A − c| + μ` tightens `Wd`.

**Fallbacks** (tell me which one is needed):
- **The cone fails:** replace CF3 and RB3 by two face facts:
  - `∀ p, p.2 1 = β 1 → p.2 0 ∈ [lo c′ 0, hi c″ 0] → lg00Hc p < E0`;
  - the same with `α 1` and `E0 < lg00Hc p`.

  These feed `hface` directly.
- **The two tori need different charts:** an affine chart change in `a` (θ unchanged), about 50 lines.
- **The order is reversed:** swap the roles of `c′` and `c″` in the instance.

## 4R. Revision 4 (2026-11-01): the `Bool` checks LG00-T2 emits and decides

**Revision 5 (2026-11-01): optional tighter torus ranges.**
- `TorusCheckData` has a new field `actRange : Option ((Fin 2 → ℚ) × (Fin 2 → ℚ)) := none`.
  - With `none` (the default, so data emitted without the field still works), the torus ranges are the domain
    clause's `centre ± (radius − μ/2)`, as before.
  - With `some (ctr, r)`, they are `[ctr_j − r_j − disp, ctr_j + r_j + disp]`, justified by kamx-adapt's real-torus
    action-range check `checkActionRangeReal c j (ctr j) (r j)` for `j = 0, 1`.
- The new hypotheses are `checkTorusRange cᵢ dᵢ.actRange = true`, trivially `true` for `none`.
- `checkConfCommon` now takes `d₁ d₂` and uses these ranges (`torusLo`, `torusHi`) in RB1–RB3.
- In Lean, `TorusFacts` carries the range (`lo`, `hi`, and `range : TorusRange c lo hi`, a certificate-data
  statement, chosen per coordinate). `certGraphTorus` and the instance use it.

Every field of `LG00ConfFacts c₁ c₂` now comes from passing `Bool` checks, parametric in the certificates
(`LG00.Confinement.lg00ConfFacts_of_checks`, `applications/lg00/LG00/Confinement/Check/Assemble.lean`).
- `c₁` is the certificate of `T′` (the lower torus in `a₁`), `c₂` that of `T″` (the upper).
- `′`/`″` are not Lean identifiers.
- The end-to-end theorem `lg00_confinement_of_checks` takes the two certified-torus statements plus the checks
  below, and concludes the confinement statement of §3.

### Data LG00-T2 emits (exact rationals)

| Record | Fields | Meaning |
|---|---|---|
| `TorusCheckData` (`d₁` for `c₁`, `d₂` for `c₂`) | `lam`, `Lam`, `Ubar`, `bound`, `actRange` (optional, rev. 5) | `λ` (TF4), `Λ` (TF5), `Ū` (TF6), `Â` for `d₁` (resp. `Ǎ` for `d₂`) (TF7); the action-range data `(ctr, r)` or `none` |
| `BoxData` (`B`) | `boxLo`, `boxHi : Fin 2 → ℚ`; `m`, `M : ℚ`; `weight : CertWeight`; `centre`, `radius : List ℚ` | the action box `[α, β]`, the derivative bounds (CF2, CF3), and the polydisc `certDomain 2 weight.rho centre radius` over the box for the disc pass |
| `InitAngleData` | **fixed by me**: `lg00RhoData` (`Check/InitData.lean`, verified by `lg00RhoData_check`) | rational bounds of `ρⱼ = √(X₀ⱼ² + Y₀ⱼ²)` to `10⁻⁴⁴`; pass `ρd := lg00RhoData` |

### Hypotheses of `lg00ConfFacts_of_checks` / `lg00_confinement_of_checks`

| # | Hypothesis | Fact(s) | Cost / how |
|---|---|---|---|
| 1 | `IsLG00Ham c₁.H`, `IsLG00Ham c₂.H` | TF1 | conjunct 1 of the torus theorems (`lg00_ham_identity` with `c.ham = lg00Ham`) |
| 2 | `checkStatic cᵢ = true`, `checkHamBounds cᵢ = true` | TF3 | sub-checks of the certifier's main check |
| 3 | `checkEnergyLevel cᵢ = true` | TF2 | `decide (E₀ = (κ/ℓ) lg00EStarQ)`, cheap |
| 4 | `KAM.Application.checkAngleGraphReal cᵢ dᵢ.lam = true` | TF4, TR1 | kamx-adapt's real-torus graph check (`v2-adapt 30a0c3ba`) |
| 5 | `checkActRow cᵢ dᵢ.Lam = true` | TF5 | real-torus bound `(2π)^{dA}·2π·Σ 2(|re c|+|im c|)|k|₁ ≤ Λ` over the half-terms of `A₁`, cheap (one `sumUp`) |
| 6 | `checkAngleSup cᵢ dᵢ.Ubar = true` | TF6 | `(2π)^{dU_i}(|a₀| + Σ 2(|re c|+|im c|)) ≤ Ū` for both angle rows, cheap |
| 7 | `checkSepLower c₁ ρd d₁.bound = true`, `checkSepUpper c₂ ρd d₂.bound = true` | TF7 | ball evaluation of `A₁` at the initial angle (`InitEval.lean`); probe: 683 terms with \|kⱼ\| ≤ 24 at `LGF` cost 3.4 s and 0.55 GB of kernel time and memory above the import baseline |
| 8 | `checkTR2Lower c₁ d₁ = true`, `checkTR2Upper c₂ d₂ = true` | TR2 | `decide`: `Â + err < a₀,₁` and `a₀,₁ < Ǎ − err`, with `err = (Λ + disp/ρ∞)(Ū + disp) + disp` |
| 8b | `checkTorusRange cᵢ dᵢ.actRange = true` | torus ranges (rev. 5) | `none`: `rfl`; `some (ctr, r)`: kamx-adapt's `checkActionRangeReal` for both actions |
| 9 | `checkBoxDeriv c₁ B = true` | CF2, CF3 | the disc pass of `c₁.ham.jet.prog` on the box polydisc, which costs as much as `checkHamBounds`' disc pass; prove it by the chunk machinery as `c₁.ham.jet.prog.balls 2 B.weight B.centre B.radius c₁.expOrder = some bs`, then `checkBoxDeriv_of_balls hb (boxInPolydisc …) (boxSlotsOk …)`, whose two `Bool`s are cheap |
| 10 | `checkConfCommon c₁ c₂ d₁ d₂ B = true` | CF1, RB1–RB4 | `decide`, exact rationals |

**Conditions inside the checks** (for choosing the data):
- **`boxInPolydisc`:** `checkWeight B.weight c₁.expHalvings c₁.expOrder`, and `centre_j − radius_j < boxLo_j`,
  `boxHi_j < centre_j + radius_j`, so the real box lies strictly inside the polydisc.
- **`boxSlotsOk`:** the `d1` slot balls of `∂H/∂a₂` (slot `J.d1.getD 3 0`) and `∂H/∂a₁` (slot `J.d1.getD 2 0`)
  satisfy `re + r ≤ −m` and `|re| + |im| + r ≤ M`.
- **`checkConfCommon`:**
  - `0 < I_c,j + ℓ boxLo_j`;
  - `0 < m`;
  - RB1: `boxLo ≤ rangeLo cᵢ`, `rangeHi cᵢ ≤ boxHi`;
  - RB2: `boxLo₀ < rangeLo c₁ 0`, `rangeHi c₂ 0 < boxHi₀`;
  - RB3: `M·(max(rangeHi c₂ 0, rangeHi c₁ 0) − rangeLo c₁ 0) < m·(boxHi₁ − rangeHi c₁ 1)` and
    `< m·(rangeLo c₁ 1 − boxLo₁)`;
  - RB4: `boxLo ≤ lg00A0Q ≤ boxHi`.

  Here `rangeLo c j = centre_j − radius_j + μ/2` and `rangeHi c j = centre_j + radius_j − μ/2` use the
  certificate's own domain data.

**Feasibility** (double-precision `T′`, `lg00_torus_N128.npz`; the bounds of checks 5–6 are sums of
coefficient moduli, not sups):
- `λ ≈ 0.28` (angle row 2);
- `Λ ≈ 0.132` (a₁ per turn);
- `Ū ≈ 0.0210` turns;
- localization error `≈ 0.0028`, against `a₀,₁ − A₁(φ₀) ≈ 0.0058`, which leaves a margin of `≈ 0.003` in TR2.

**Tighter ranges (revision 5):** if RB3 is tight with the domain-clause ranges, set `actRange := some (ctr, r)`.

## 5. Modules (`applications/lg00/LG00/Confinement/`)

| Module | Imports | Content |
|---|---|---|
| core `KAM.Application.Confinement.{GlobalODE, Periodic, Level, TwoTorus}` | Mathlib | the general lemmas of §2.1–2.3 (moved to the core by LIFT-CONF, landed `ad43b900`; the LG00 copies are deleted, LG00-CONF-SWITCH) |
| `Localize` | kamx-adapt's adapter (`KAM.Application.GraphCert`) | the `a₁` Lipschitz bound and the localization (§2.4) |
| `InitialPoint` | `LG00` model | §1 |
| `Facts` | `InitialPoint`, certificate defs | `LG00ConfFacts` |
| `Instance` | all | `lg00_confinement_of` |
| `Check/RealFourier` | core | real-torus bounds of `CertRealPoly` and of embedding components |
| `Check/Embedding` | `RealFourier`, `Facts`, kamx-adapt's `GraphCheck` | `checkEnergyLevel`, `checkActRow`, `checkAngleSup`, `torusFacts_of_checks` |
| `Check/InitEval` | `Embedding` | `checkRhoEncl`, `checkSepLower`, `checkSepUpper` (ball evaluation at the initial angle) |
| `Check/InitData` | `InitEval` | `lg00RhoData`, `lg00RhoData_check` |
| `Check/Box` | `Bridge`, core `Sound.Ham` | `BoxData`, `checkBoxDeriv`, `checkBoxDeriv_of_balls`, `checkBoxDeriv_sound` |
| `Check/Assemble` | all | `TorusCheckData`, `checkTR2Lower`/`Upper`, `checkConfCommon`, `lg00ConfFacts_of_checks`, `lg00_confinement_of_checks` |
| `Main` | `Check/Assemble`, `Check/InitData` | `LG00TorusStatement`, the windows, `lg00_confinement_assembly` (imported by LG00-T2) |
| `Final/{BoxCheck, Common, Assembly}` | the LG00-T2 data, `Main` | `conf_boxDeriv`, `conf_commonChecks`, `lg00_confinement_of_tori` (§7 Revision P) |
| `Theorem1` | `Final/Assembly`, the packed route's `LG00.X` torus theorems | `bijective_angle_of_torusFacts`, `E0_eq_orbitEnergy`, the hypothesis-free `lg00_confinement` (§7 Revision C) |

The model names (`lg00Ham`, `lg00Hc`, `lg00Psi`, `lg00TorusWith`, …) are the current `KAM.LG00Cert.*` ones; they are
re-pointed to wherever the package puts them.

## 6. Deviations and owner questions (overnight: conservative options taken)

- **D-CONF-1, the model.** LG00's Theorem 1 is stated for (19), Birkhoff-normalized and truncated at order 70, with
  the Table 4 point (p. 3, below Theorem 1; E from (19) truncated at s = 35, p. 22). This design follows the brief:
  the secular model (11), in which the campaign's tori are certified, with the Table 3 point. The models differ by the
  truncation remainders of LG00's normalization. `E* = H₁₁(Table 3) = −1.6986715764625·10⁻⁷` lies in LG00 (52).
  Not an erratum.
- **D-CONF-2, the region.** "Between the tori" is stated in the chart, over the orbit's own angle, with the
  separating action `a₁`. This replaces LG00's Kolmogorov coordinates `P′₁, P″₁`. It is the same order statement
  (LG00 p. 23), up to the near-identity change of variables.
- **Owner question Q-CONF-1.** Is the normal-mode-action corollary the right "readable" physical form? The
  alternative is bounds on `(ξ, η)` themselves, or on the eccentricities through eq. (2). The conservative choice
  is the actions (exact, chart-free).

## 7. The final theorem (template, filled in when LG00-T2's kernel run finishes)

**Revision C (ADOPTED and implemented, 2026-11-02; AUDIT-LG00-CONF-PACKED-1 C1, C2).** Owner decision (Scott,
2 Nov ~08:20 UTC): "Approve v2, replace".
- **The theorem:** the statement below is now **the** theorem `LG00.Confinement.lg00_confinement`
  (`LG00/Confinement/Theorem1.lean`).
- **The old statement:** Revision P's statement no longer exists as a declaration. Its proof term,
  `lg00_confinement_of_tori` applied to the three packed-route theorems, is inlined as the first step of the new
  proof.

The statement adds two things the Revision P statement left inside its proof:
- **C1, the model and the energy surface:** both certificate Hamiltonians are model (11) in the chart
  (`IsLG00Ham`, TF1). Both certificate energy levels are the orbit's: `E₀ = (κ/ℓ) H₁₁(Table 3)`, the TF2 pin
  `E₀ = κ/ℓ · lg00EStarQ` rewritten with `lg00H11_table3`. With the energy clause of `lg00TorusWith`
  (`c.H (K∞ θ) = E₀` on the strip), both tori then lie on the orbit's energy surface, read off the statement alone.
- **C2, "between" as stated:** each torus is a graph over the angles (`θ ↦ (realRestriction K θ).1` is a bijection of
  `ℝ²`). The order clause holds for **every** torus point over the orbit's angle, not for some point (`∀ θ₁ θ₂`
  in place of `∃ θ₁ θ₂`). By the graph clause there is exactly one such point on each torus, so the clause is not
  vacuous.

Every other conjunct is Revision P's, verbatim, and the new statement implies the old one (surjectivity gives the
`θ`'s). The theorem:

```lean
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
              (realRestriction K₁ θ₁).2 0 < p.2 0 ∧ p.2 0 < (realRestriction K₂ θ₂).2 0
```

Two helpers, in the same module (`Theorem1.lean`, so that the 14 shared `LG00.Confinement` modules stay
byte-identical to `lg00-app`'s and `lg00-packed`'s):

```lean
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
```

The proof. The per-torus facts are rebuilt from the same checks (`torusFacts_of_checks`), and the graph property
is kamx-adapt's `CertifiedTorusAt.isAngleGraph`:

```lean
  := by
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
```

**Checked (2026-11-02 08:30 UTC):**
- **`scripts/lg00conf/build_final.sh`:** `FINAL OK`. `Theorem1` 2.3 s, 2.6 GB; the whole run 25 s.
- **Axioms:** `#print axioms LG00.Confinement.lg00_confinement` gives `[propext, Classical.choice, Quot.sound]`.
- **Binders:** none.
- **Package options:** `Theorem1` also compiles under the LG00 package's options (`autoImplicit false` and the five
  linters) with exit 0 and no messages.
- **Before adoption (03:00 UTC):** the same text was checked as a scratch module, `lg00_confinement_v2`.

**Release:** kamx-pk-gen's `lg00-release` carries the same file with the release's two import lines
(`LG00.TP.Packed`, `LG00.TPP.Packed`) and one docstring line changed (handoff, LG00-CONF-V2).

**Still to do:** the audit's statement checks on the new theorem (binders, conjunct table, axiom walk): a
re-audit, the orchestrator's call.

**Revision P (packed route, owner decision 2026-11-01; implemented).** The final theorem is
`LG00.Confinement.lg00_confinement` in `LG00/Confinement/Theorem1.lean`. It is `lg00_confinement_of_tori`
(`Final/Assembly.lean`) applied to kamx-pk-cons' bridge theorems `LG00.TP.lg00_kamTorusStatement_packed`,
`LG00.TPP.lg00_kamTorusStatement_packed` and `LG00.TPP.lg00_hamBounds_packed` (modules `LG00B.X.Main`). These are
the packed route's theorems about LG00's own certificates.
- **Statement:** the statement below, verbatim. Superseded by Revision C (2026-11-02): the theorem now has the
  Revision C statement, and this one is only its inlined first step.
- **Replaced names:** `conf_static`/`conf_hamBounds` become `LG00.X.lg00_checkStatic`/`LG00.TP.lg00_hamBounds`.
  `conf_box`/`conf_common` become `conf_boxDeriv`/`conf_commonChecks` (`Final/BoxCheck`, `Final/Common`). See the
  LG00-CONF-PACKED handoff section.

**Revision F1 (AUDIT-LG00-T2-STMT-1 F1).** LG00-T2's `lg00_kamTorus` has three conjuncts, so the template passes
`LG00.X.lg00_kamTorusStatement` (the two-conjunct form) to the assembly, not `lg00_kamTorus`. The final theorem
goes in a new module because of an import cycle (see below).

**Built now** (`applications/lg00/LG00/Confinement/Main.lean`):
- `LG00TorusStatement c ω P := IsLG00Ham c.H ∧ ∃ K∞ s∞, lg00TorusWith c ω K∞ s∞ ∧ P s∞`: TF1 and the certified
  torus with its window.
  - Only this two-conjunct form `A ∧ ∃ …`, written out, is accepted by definitional unfolding.
  - LG00-T2's `LG00.X.lg00_kamTorus` has three conjuncts, `A ∧ B ∧ ∃ …`, where `B` is the energy pin
    `lg00Cert.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ`. It is therefore **not** an `LG00TorusStatement`.
  - LG00-T2 provides the two-conjunct form as `LG00.X.lg00_kamTorusStatement := ⟨lg00_kamTorus.1,
    lg00_kamTorus.2.2⟩` (in `TP/Main.lean` and `TPP/Main.lean`). That is what the assembly takes.
  - The pin `B` is the TF2 fact itself: `checkEnergyLevel c = decide (c.params.E0 = …)`. LG00-T2 proves TF2 separately
    as `conf_energy`.
- `lg00WindowTP`, `lg00WindowTPP`: the eq. (51) windows with `ω₂ = (s∞/s₀) ω₂,centre`, `s₀ = 1000001/1000000`, as
  in LG00-T2's plan (ω* keeps `s₀`; the certificate's `s = s₀ λ`). If LG00-T2's window literal differs, pass its
  own predicate as `P`; the assembly is parametric in it.
- `lg00_confinement_assembly`: the confinement statement of §3 from the two `LG00TorusStatement`s, `d₁ d₂ :
  TorusCheckData`, `B : BoxData`, and the check equations of §4R, with `ρd := lg00RhoData` fixed.

**Names provided by LG00-T2.** These are on `lg00-app`, still untracked at AUDIT-LG00-T2-STMT-1:
- `LG00/X/Main.lean`: `lg00_kamTorus`, `lg00_kamTorusStatement`, `conf_static` and `conf_hamBounds`;
- `LG00/X/Final/Conf.lean`: `lg00ConfData`, `conf_energy`, `conf_angle`, `conf_act`, `conf_sup`, `conf_sep`, `conf_tr2`
  and `conf_range`;
- `LG00/Box/Data.lean`: `LG00.lg00ConfBox`;
- `LG00/ConfCommon.lean`: `LG00.conf_box` and `LG00.conf_common`.

`X` ranges over `TP` (T′, lower, certificate `c₁`) and `TPP` (T″, upper, certificate `c₂`), in namespace `LG00.X`:

| Name | Type |
|---|---|
| `LG00.X.lg00Cert` | `TorusCertificate 2 LGF` |
| `LG00.X.lg00_kamTorus` | three conjuncts: TF1 ∧ `lg00Cert.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ` ∧ `∃ K∞ s∞, lg00TorusWith lg00Cert ω_X K∞ s∞ ∧ (window_X s∞)` (not an `LG00TorusStatement`) |
| `LG00.X.lg00_kamTorusStatement` | `LG00TorusStatement lg00Cert ω_X lg00Window_X` (ω_TP = `lg00OmegaStar`, ω_TPP = `lg00OmegaStarPP`), `:= ⟨lg00_kamTorus.1, lg00_kamTorus.2.2⟩`; **this** is what the assembly takes |
| `LG00.X.lg00ConfData` | `TorusCheckData` |
| `LG00.X.conf_static`, `conf_hamBounds` | `checkStatic lg00Cert = true`, `checkHamBounds lg00Cert = true` (from the main check) |
| `LG00.X.conf_energy`, `conf_angle`, `conf_act`, `conf_sup`, `conf_range` | the checks 3–6 and 8b of §4R |
| `LG00.TP.conf_sep`, `LG00.TPP.conf_sep` | `checkSepLower … lg00RhoData …`, `checkSepUpper … lg00RhoData …` |
| `LG00.TP.conf_tr2`, `LG00.TPP.conf_tr2` | `checkTR2Lower`, `checkTR2Upper` |
| `LG00.lg00ConfBox`, `LG00.conf_box`, `LG00.conf_common` | `BoxData`; `checkBoxDeriv LG00.TP.lg00Cert lg00ConfBox = true` (disc pass in chunks + `checkBoxDeriv_of_balls`); `checkConfCommon LG00.TP.lg00Cert LG00.TPP.lg00Cert LG00.TP.lg00ConfData LG00.TPP.lg00ConfData lg00ConfBox = true` |

**The hypothesis-free theorem.** It goes in a **new module**, e.g. `LG00/Confinement/Theorem1.lean`
(`LG00.Confinement.Theorem1`), importing `LG00.TP.Main`, `LG00.TPP.Main` and `LG00.ConfCommon`. It cannot be appended
to `LG00.Confinement.Main`, which `LG00.TP.Final.Freq` imports: that would be an import cycle. The theorem:

```lean
theorem lg00_confinement :
    ∃ z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      z 0 = lg00Table3 ∧ (∀ t, HasDerivAt z (lg00H11Field (z t)) t) ∧
      (∀ (a b : ℝ) (z' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)), a < 0 → 0 < b → z' 0 = lg00Table3 →
        (∀ t ∈ Set.Ioo a b, HasDerivAt z' (lg00H11Field (z' t)) t) →
          ∀ t ∈ Set.Ioo a b, z' t = z t) ∧
      (∀ t, lg00H11 (z t).1 (z t).2 = lg00H11 lg00Table3.1 lg00Table3.2) ∧
      (∀ t j, ((lg00Ic j + lg00Ell * LG00.lg00ConfBox.boxLo j : ℚ) : ℝ) < lg00NormalAction (z t) j ∧
        lg00NormalAction (z t) j < ((lg00Ic j + lg00Ell * LG00.lg00ConfBox.boxHi j : ℚ) : ℝ)) ∧
      ∃ (K₁ K₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (s₁ s₂ : ℝ),
        lg00TorusWith LG00.TP.lg00Cert lg00OmegaStar K₁ s₁ ∧ lg00WindowTP s₁ ∧
        lg00TorusWith LG00.TPP.lg00Cert lg00OmegaStarPP K₂ s₂ ∧ lg00WindowTPP s₂ ∧
        ∀ t, ∃ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), p ∈ lg00PositivePhase ∧ lg00Psi p = z t ∧
          ∃ θ₁ θ₂ : Fin 2 → ℝ,
            (realRestriction K₁ θ₁).1 = p.1 ∧ (realRestriction K₂ θ₂).1 = p.1 ∧
            (realRestriction K₁ θ₁).2 0 < p.2 0 ∧ p.2 0 < (realRestriction K₂ θ₂).2 0 :=
  lg00_confinement_assembly LG00.TP.lg00_kamTorusStatement LG00.TPP.lg00_kamTorusStatement
    LG00.TP.lg00ConfData LG00.TPP.lg00ConfData LG00.lg00ConfBox
    LG00.TP.conf_static LG00.TP.conf_hamBounds LG00.TPP.conf_static LG00.TPP.conf_hamBounds
    LG00.TP.conf_energy LG00.TPP.conf_energy LG00.TP.conf_angle LG00.TPP.conf_angle
    LG00.TP.conf_act LG00.TPP.conf_act LG00.TP.conf_sup LG00.TPP.conf_sup
    LG00.TP.conf_sep LG00.TPP.conf_sep LG00.TP.conf_tr2 LG00.TPP.conf_tr2
    LG00.TP.conf_range LG00.TPP.conf_range LG00.conf_box LG00.conf_common
```

Once the data are known, the box bounds in the conclusion can be restated with their literal rationals (`I_c,j + ℓ α_j`,
`I_c,j + ℓ β_j`) through a `norm_num` corollary. Expected axioms: `[propext, Classical.choice, Quot.sound]`.
