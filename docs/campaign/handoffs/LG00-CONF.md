# LG00-CONF handoff: the confinement theorem (LG00 Theorem 1 for the model (11))

Brief: `/home/scott/kam-tools/briefs/LG00-CONF.md`. Branch `lg00-conf` (from `lg00-cert` at `51e1b538`), worktree
`/home/scott/KAM-dev-worktrees/lg00-conf`. Local commits only; never pushed or merged. Design:
`docs/campaign/design/LG00-CONFINEMENT.md` (facts revision 2, after kamx-adapt's graph adapter).

## Answer

**The confinement theorem is proved, conditionally on its two kinds of input.** The inputs are the two
certified-torus statements and the named certificate-side facts `LG00ConfFacts c₁ c₂`, which LG00-T2 will provide.
The result is `LG00.Confinement.lg00_confinement_of` (`applications/lg00/LG00/Confinement/Instance.lean`).

It states that the solution `z` of Hamilton's equations of LG00's (11), started at the Table 3 point:
- exists for all time;
- is the only global solution through that point;
- keeps the energy `H₁₁(Table 3)`;
- keeps both normal-mode actions in explicit open intervals;
- lies, at every time, strictly between the two certified tori: over its own angle, its chart action `a₁` is
  strictly between theirs.

Axioms: `[propext, Classical.choice, Quot.sound]`. No `sorry` and no heartbeat options.

**Not built under `applications/`.** As instructed, every module was compiled from a scratch copy, with
`lake env lean`, one process at a time under a 4 GB cap. Two inputs are not on this branch yet:
- **kamx-adapt's adapter:** `KAM.Application.{RealTorus,Graph,Certified,GraphCert}` at `v2-adapt c19e86d8`, compiled
  from scratch copies against this worktree's core;
- **the LG00 model:** referenced under its current names `KAM.LG00Cert.*` (Model, Ham, `Physical.{Chart,Transport,
  HamIdentity}`). On `lg00-app` the same files live under `LG00.*`; see "Porting" below.

**The final theorem without hypotheses (`LG00.Confinement.lg00_confinement`, `Main.lean`)** is a short application
of `lg00_confinement_of` to:
- LG00-T2's two theorems, each in the form `∃ K s, lg00TorusWith c ω K s ∧ window`;
- LG00-T2's proofs of the `LG00ConfFacts` fields.

I write it as soon as those land; the statement is fixed below.

## Files (`applications/lg00/LG00/Confinement/`, 1697 lines)

| Module | Imports | Content |
|---|---|---|
| `GlobalODE` (128) | Mathlib | `exists_global_solution` (bounded globally Lipschitz autonomous field ⇒ solution on ℝ: Picard–Lindelöf on `[−n−1, n+1]`, glued by uniqueness); `clampBox` (1-Lipschitz, identity on the box) |
| `Level` (175) | Mathlib | `Phase`, `boxSet`; `eq_of_energy_eq` (on the box, a level point is determined by `(θ, a₁)` when `∂H/∂a₂ < 0`); `face_of_cone` (the faces `a₂ = α₂, β₂` are off the level between the tori) |
| `TwoTorus` (255) | the two above | `GraphTorus`; **`twoTorus_confinement`** (the general 2-dof non-crossing/confinement theorem, chart level) |
| `Periodic` (93) | Mathlib | `exists_lipschitzOnWith_of_periodic` (a `C¹` `ℤ²`-periodic map is Lipschitz and bounded on `ℝ² × [α, β]`) |
| `Localize` (139) | adapter | `abs_act₁_sub_le` (the exact torus's `a₁` is `(Λ + d/ρ)`-Lipschitz), `norm_angle_sub_le`, **`abs_act₁_sub_ref_of_angle`** (localization over an angle) |
| `InitialPoint` (176) | `KAM.LG00Cert.Physical.Transport` | `lg00Table3`, `lg00EStarQ` (`lg00H11_table3`), `lg00X0Q`, `lg00Y0Q`, `lg00I0Q`, `lg00A0Q`, `lg00IsInitAngle`, `exists_isInitAngle`, `lg00Psi_of_isInitAngle`, `lg00NormalAction`, `lg00NormalAction_lg00Psi` |
| `Field` (136) | Transport, `Periodic` | `fderiv_hamiltonianVectorField` (`DH(X_H) = 0`), analyticity/continuity/periodicity of `lg00Hc` and `X_{lg00Hc}`, `exists_lipschitz_hamField` |
| `Facts` (138) | adapter, `KAM.LG00Cert.Ham` | `TorusFacts`, `LowerFacts`, `UpperFacts`, `LG00ConfFacts` (design §4, revision 2) |
| `CertTorus` (163) | `HamIdentity`, the above | `realHam_eq_lg00Hc`, `re_mem_range_of_ball` (domain clause ⇒ action range), **`certGraphTorus`** (a certified LG00 torus as a `GraphTorus`, via the adapter), `abs_graph₁_sub_le` |
| `Bridge` (102) | `CertTorus` | `lg00Hc_fderiv_act_eq`, **`der₂_of_complex`, `der₁_of_complex`** (CF2/CF3 from complex bounds on a domain), `lg00_solution_unique` |
| `Instance` (192) | all | **`lg00_confinement_of`** |

Design doc: `docs/campaign/design/LG00-CONFINEMENT.md`. This handoff: `docs/campaign/handoffs/LG00-CONF.md`.

## Exact statements

The general lemma (pure mathematics, Mathlib only):

```lean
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
  mem_Icc : ∀ θ, (k θ).2 ∈ Icc lo hi

theorem twoTorus_confinement {V : Phase → Phase} {H : Phase → ℝ} {E : ℝ}
    {α β lo₁ hi₁ lo₂ hi₂ : Fin 2 → ℝ} {K : ℝ≥0} {C m : ℝ}
    (T₁ : GraphTorus V H E lo₁ hi₁) (T₂ : GraphTorus V H E lo₂ hi₂)
    (hV : LipschitzOnWith K V (boxSet α β)) (hVC : ∀ p ∈ boxSet α β, ‖V p‖ ≤ C)
    (hH : Continuous H) (hHd : ∀ p ∈ boxSet α β, DifferentiableAt ℝ H p)
    (hHV : ∀ p ∈ boxSet α β, fderiv ℝ H p (V p) = 0)
    (hm : 0 < m) (hHm : ∀ p ∈ boxSet α β, fderiv ℝ H p ((0 : Fin 2 → ℝ), Pi.single 1 1) ≤ -m)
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

The LG00 instance:

```lean
theorem lg00_confinement_of {α₁ α₂ : Type} [CertArith α₁] [LawfulCertArith α₁] [CertArith α₂]
    [LawfulCertArith α₂] {c₁ : TorusCertificate 2 α₁} {c₂ : TorusCertificate 2 α₂}
    {ω₁ ω₂ : Fin 2 → ℝ} {P₁ P₂ : ℝ → Prop}
    (hT₁ : ∃ Kinf sinf, lg00TorusWith c₁ ω₁ Kinf sinf ∧ P₁ sinf)
    (hT₂ : ∃ Kinf sinf, lg00TorusWith c₂ ω₂ Kinf sinf ∧ P₂ sinf)
    (hF : LG00ConfFacts c₁ c₂) :
    ∃ z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      z 0 = lg00Table3 ∧ (∀ t, HasDerivAt z (lg00H11Field (z t)) t) ∧
      (∀ z' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ), z' 0 = lg00Table3 →
        (∀ t, HasDerivAt z' (lg00H11Field (z' t)) t) → z' = z) ∧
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

The hypotheses of the instance: the two certified-torus statements (their `lg00TorusWith` conjunct, plus a
predicate on the same `s∞`, i.e. the eq. (51) windows of `Γ′`/`Γ″`) and `LG00ConfFacts c₁ c₂`. The structure's fields
are the facts TF1–TF7, TR1–TR2, CF1–CF3 and RB1–RB4 of design §4, revision 2. Each is a statement about certificate
data, about `lg00Hc` on the box, or a rational inequality, never about the exact tori. LG00-T2 has the list
(`lg00-app:docs/campaign/handoffs/LG00-T2.md`, item 4); revision 2 was relayed.

## Approach

All of it happens in the certificate chart `(θ, a)`, on the universal cover `ℝ² × ℝ²`.
1. **Graph tori.** A certified torus is a graph over the angles. kamx-adapt's `CertifiedTorusAt.isAngleGraph` takes
   `AngleNearId` (TF4) and the margin TR1, and gives `Θ = (torusAngle k)⁻¹`; `isRealModelTorus.congr` gives the flow
   and energy for `lg00Hc`. The domain clause bounds the torus's actions in `[centre ± (radius − μ/2)]`.
2. **The barrier and non-crossing.** The barrier is `g = a₁ − G(θ)`. On the level `H = E` inside the box,
   `∂Hc/∂a₂ ≤ −m < 0` pins `a₂`, so `g = 0` only on the torus. An orbit through a torus point is the torus orbit by
   uniqueness for the clamped field, and the initial point is on neither torus.
3. **Confinement.** The set of times at which the orbit is in the open box, on the level and strictly between the
   graphs is clopen in `ℝ`:
   - **open**, because energy is conserved inside the box;
   - **closed**, because a limit point is in the closed region, which lies in the open box by the faces
     (`face_of_cone`) and touches neither torus.
   Global existence: the field clamped to the box is globally Lipschitz and bounded (`Periodic`), so its solution
   is global (`GlobalODE`); since the orbit stays in the box, it is a solution of the true field.
4. **Separation at the initial point (`Localize`).** Over the initial angle φ₀ the torus's `a₁` is within
   `(Λ + disp/ρ∞)(Ū + disp) + disp` of the emitted torus's value at φ₀. This uses the adapter's Cauchy estimate at
   real points, TF5 and TF6. TF7 with TR2 then puts `a₀,₁` strictly between the tori.
5. **Physical time.** `z(τ) = Ψ(w(τ/(2πκ)))`, by LG00-PHYS's `lg00_transport`. The energy and normal-mode actions
   go through `Ψ` (`lg00NormalAction_lg00Psi`); uniqueness of solutions follows from analyticity of
   `lg00H11Field`, hence local Lipschitz bounds.

## Checks and output

- **Per module:** `scratchpad/chk.sh <module>` (`lake env lean -R … -o …`, `systemd-run --scope -p MemoryMax=4G`,
  `nice -n 5`, one process at a time). All 11 modules give no errors and no warnings. Times are 1.4–5.2 s and peak
  RSS 1.5–2.1 GB, which is the import baseline.
- **The adapter:** the four `KAM.Application` modules of `v2-adapt c19e86d8`, compiled as scratch copies against
  this worktree's core, give no errors.
- **`#print axioms`** (scratch file, peak RSS 3.7 GB):
  ```
  'LG00.Confinement.lg00_confinement_of' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.twoTorus_confinement' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.certGraphTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.abs_graph₁_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.lg00Psi_of_isInitAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.exists_lipschitz_hamField' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.face_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.exists_global_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Hygiene:**
  - no line over 100 characters (`awk`);
  - no `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/option overrides (`grep`);
  - `decide +kernel` only for the exact rational identities of the initial point (`Q⁻ᵀX₀ = ξ`, `QY₀ = η`,
    `QᵀQ⁻ᵀ = 1`, `I₀ > 0`).
- **One default-heartbeat timeout:** an `exact congrArg …` that unfolded `lg00Psi`. I refactored it into a `rfl`
  lemma (`lg00Hc_eq`); no option was used.
- **`scripts/lint_sources.sh`:** the only flag on my files was one docstring line in `Instance.lean` (135
  characters), since fixed in `78627e7e`. Everything else it reports is already on `lg00-cert`:
  - `scripts/sjs/lg00cert/BallsDump.lean`;
  - lines over 100 characters in `KAM/LG00Cert/Kernel|Pilot`;
  - the stale generated `KAM.lean`.

  It reports no module-check failure for my files. `FROZEN-ANCHOR GUARD OK`. The ABI stage stops on an olean
  missing from this worktree's snapshot (`KAM/Frozen/Planetary/Theorems/FixedSunPlanetaryKAM.olean`), as in
  LG00-PHYS's run.

## Open issues

1. **Porting to `lg00-app`.** Replace `KAM.LG00Cert` with `LG00` in the imports and drop the `open KAM.LG00Cert`
   lines. The modules used are `KAM.LG00Cert.Physical.Transport`, `KAM.LG00Cert.Ham` and
   `KAM.LG00Cert.Physical.HamIdentity`. The model and Transport are byte-identical up to the namespace on `lg00-app`.
   `lg00Ham` and `lg00_ham_identity` are not ported yet: `CertTorus.lg00Ham_eval_real` is the one place that uses
   the identity, and it is re-pointed to wherever LG00-T2 puts it.
2. **The adapter** must be merged into the core (`v2-adapt`) before the package builds.
3. **The final theorem** waits for LG00-T2's statements and facts. If the order of the tori in `a₁` turns out
   reversed (design §3), swap `c₁`/`c₂` in `Main`. If the cone RB3 fails, add the face-fact variant (design §4,
   "Fallbacks", ~30 lines).
4. **Uniqueness is among global solutions.** The local-interval version (a solution on `(a, b) ∋ 0` is `z` there)
   would need a Lipschitz bound on a compact set containing both orbits; it is not done.

## Suspected errata and deviations

- **Errata in LG00:** none found. Table 3 was checked against the page image of p. 8. The p. 23 numbers agree with
  ours: LG00 give the initial point at `P′₁ ∈ [1, 2.1]·10⁻⁵`; the double-precision `T′` gives `1.56·10⁻⁵` in `I₁`.
- **D-CONF-1, the model.** LG00's Theorem 1 is stated for (19), Birkhoff-normalized and truncated at order 70, with
  the Table 4 point (p. 3, below Theorem 1; E from (19) truncated at s = 35, p. 22). Following the brief, the theorem
  is about the secular model (11) and the Table 3 point. `E* = H₁₁(Table 3) = −1.6986715764625·10⁻⁷` lies in
  LG00 (52).
- **D-CONF-2, the region.** "Between the tori" is stated in the certificate chart: over the orbit's own angle, its
  action `a₁` is between the tori's. This replaces LG00's Kolmogorov coordinates `P′₁, P″₁`; it is the same order
  statement up to a near-identity change of variables.
- **D-CONF-3, naming.** `T′`, `T″` are `c₁`, `c₂` in Lean, because `′` and `″` are not identifier characters.
- **Owner question Q-CONF-1** (deferred, overnight mode): is the normal-mode-action corollary the right readable
  physical form? The alternatives are bounds on `(ξ, η)` or on the eccentricities through eq. (2). The conservative
  choice taken is the actions, which are exact and chart-free.
