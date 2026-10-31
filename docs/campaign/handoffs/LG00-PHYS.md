# LG00-PHYS handoff: LG00's Hamiltonian identity and the physical torus

Brief: `/home/scott/kam-tools/briefs/LG00-PHYS.md`. Branch `lg00-phys` (worktree
`/home/scott/KAM-dev-worktrees/lg00-phys`), from `lg00-cert` at `ae15094d`. Commits `012d8ef0` (identity),
`92754a17` (positivity, transport, corollary), and this handoff. Never pushed or merged.

## Answer

All three results are proved, sorry-free, with only `[propext, Classical.choice, Quot.sound]`:

1. `KAM.LG00Cert.lg00_ham_identity`: conjunct 1 of `lg00_kamTorus`, verbatim (checked by elaboration: see the
   scratch check below).
2. `KAM.LG00Cert.lg00_positive_actions`: the positivity lemma (audit §4), derived from the domain clause and the
   certificate's domain data; also `lg00_realRestriction_mem_positivePhase` (the same, as `Re ∘ K∞ ∘ ι` taking
   values in `lg00PositivePhase`).
3. `KAM.LG00Cert.lg00_physical_orbits`: the physical corollary. Its only hypothesis is the exact conjunction of
   `lg00_kamTorus`. It does not import `KAM.LG00Cert.Main`.

`Model.lean` was not modified. No file outside `KAM/LG00Cert/Physical/` and this handoff was touched.

## Files

| File | Lines | Content |
|---|---:|---|
| `KAM/LG00Cert/Physical/Defs.lean` | 31 | `lg00H11Field`: Hamilton's equations of (11) in LG00's (momentum ξ, position η) order |
| `KAM/LG00Cert/Physical/Poly.lean` | 298 | verified sparse rational polynomials in 7 variables: sorted merge, `mul`, `pow`, the reduction modulo `x₂²+x₃²=1`, `x₄²+x₅²=1`, `x₆²=2`, the zero check and its soundness `Poly.eval_eq_of_check` |
| `KAM/LG00Cert/Physical/Reify.lean` | 419 | the environment `lg00Env θ a` (`σ_j = √(1+(ℓ/I_c,j)a_j)`, `cos/sin 2πθ_j`, `√2`); `reify` of `HamExpr` with soundness `reify_sound` and `reify_nonvanishing`; `rhsPoly` (the table at `ξ = Q⁻ᵀX`, `η = QY`) with `eval_rhsPoly`; the check `hamCheck` |
| `KAM/LG00Cert/Physical/HamIdentity.lean` | 50 | `hamCheck_eq_true` (`decide +kernel`) and `lg00_ham_identity` |
| `KAM/LG00Cert/Physical/Positivity.lean` | 72 | `lg00Cert_D_act_pos`, `lg00_positive_actions`, `lg00_realRestriction_mem_positivePhase` |
| `KAM/LG00Cert/Physical/Chart.lean` | 204 | `lg00Psi` (the chart on the whole phase space; `= lg00Chart` on `lg00PositivePhase`), its explicit derivative `lg00dPsi` (`lg00Psi_fderiv_apply`), `analyticAt_lg00Psi`, `lg00Psi_add_int` |
| `KAM/LG00Cert/Physical/Transport.lean` | 225 | `transport_algebra`, `Q⁻ᵀQᵀ = 1` (exact, `decide +kernel` on ℚ), `lg00dPsi_transport`, `lg00Hc = (κ/ℓ) H₁₁∘Ψ`, `lg00_transport` |
| `KAM/LG00Cert/Physical/Orbits.lean` | 211 | holomorphy of `lg00Cert.H` on the square-root domain, the real/complex field bridge `lg00_hamField_real`, `lg00_physical_orbits` |

## Exact statements

```lean
theorem lg00_ham_identity :
    ∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)

theorem lg00_positive_actions {Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)}
    (hdom : ∀ θ ∈ complexStrip 2 lg00Cert.params.rhoInf,
      Metric.ball (Kinf θ) ((lg00Cert.params.μ : ℝ) / 2) ⊆ lg00Cert.D)
    (θ : Fin 2 → ℝ) (j : Fin 2) :
    0 < lg00Act (fun i => ((Kinf (fun k => (θ k : ℂ))).2 i).re) j

/-- Hamilton's equations of LG00's (11) in LG00's (momentum ξ, position η) order. -/
def lg00H11Field (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun j => -fderiv ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00H11 w.1 w.2) z (0, Pi.single j 1),
    fun j => fderiv ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00H11 w.1 w.2) z (Pi.single j 1, 0))

theorem lg00_physical_orbits
    (h : (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧
    ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),
      lg00TorusWith lg00Cert lg00OmegaStar Kinf sinf ∧
      |1 + (sinf / (lg00Cert.params.s : ℝ)) * (-0.000259234375151694060 : ℝ) /
        0.000259234375151694060| ≤ 5e-10) :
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
```

**Relation to the audit's §6 text (deviations, all strengthening).** The conclusion is the audit's proposed text
(conjuncts 1–6, verbatim apart from line breaks), plus two conjuncts:
- the eq. (51) window on the same `s∞` (the brief asks for it);
- a final conjunct linking `L` to the certified torus. `L = Ψ ∘ Re K∞` for a `K∞` with
  `lg00TorusWith lg00Cert lg00OmegaStar K∞ s∞`, with the same `s∞`, and `Re K∞` takes values in the source
  chart's domain. So `L` is `lg00Chart` applied to the certified torus, not an unrelated torus (audit §4: "This
  helper must concern the same `Kinf`").

`realRestriction` is the landed `KAM.realRestriction K x = Re (K (ι x))` (`KAM/Strip/RealRestriction.lean`).

## Approach

**(1) The identity: a verified polynomial normal form and one kernel check.** At a real point with positive
actions, both sides are polynomials in seven variables: `σ_j = √(I_j/I_c,j)`, `cos 2πθ_j`, `sin 2πθ_j` and `√2`.
- `reify` maps the certificate's `HamExpr` node by node:
  - `a_j = (I_c,j/ℓ)(σ_j² − 1)`;
  - `cos 2π(k·θ)` through the angle-addition recursion;
  - the square-root nodes `√(1 + (ℓ/I_c,j) a_j)` to `σ_j` (the pattern is checked; any other node gives `none`).
- `rhsPoly` is the coefficient table at `X_j = s_j σ_j cos 2πθ_j √2`, `Y_j = s_j σ_j sin 2πθ_j √2`, with
  `s_j = √(I_c,j)` exactly rational: `253/10000` and `91141/5000000`.
- Soundness lemmas: `reify_sound` and `eval_rhsPoly` (induction over `HamExpr` and over the table list; nothing is
  unfolded entry by entry).
- `hamCheck_eq_true : hamCheck = true` by `decide +kernel`. It reduces `reify lg00Ham − rhsPoly` modulo
  `cos² + sin² = 1`, `√2² = 2` and checks that every coefficient vanishes. The arithmetic is exact `ℚ`, there is no
  native code, and it takes about 6 s.
- `Poly.eval_eq_of_check` turns the check into the identity.
- No `ring` or `norm_num` runs on the 69 coefficients. Polynomials are sorted lists merged in lexicographic monomial
  order, so intermediate results stay collected.

**(2) Positivity.**
- Every real angle lies in the strip (`ρ∞ = 29/5000000 > 0`), and the ball of radius `μ/2 = 1/200000 > 0` contains
  its centre, so `K∞(ι θ) ∈ D`.
- `D`'s polydisc gives `|Re a_j − c_j| ≤ ‖a_j − c_j‖ < r_j`.
- `I_c,j + ℓ(c_j − r_j) > 0` by `linarith` on the exact rationals (`lg00Cert_D_act_pos`).

**(3) The corollary.** Take `L = lg00Psi ∘ realRestriction K∞`.
- **Analytic, periodic, derivative.** `KAM.real_restriction` makes `Re ∘ K∞ ∘ ι` analytic and `ℤ²`-equivariant,
  with derivative equal to the restriction of the complex one.
- **The chart.** `lg00Psi` is analytic on positive actions (√ via `ContDiffAt.sqrt … |>.analyticAt`) and
  `ℤ²`-periodic.
- **Energy.** The energy clause, with `lg00_ham_identity` at the real point, gives `(κ/ℓ) H₁₁(L θ) = E₀`.
- **Hamilton's equations, step 1: the real field.** On the square-root domain `lg00Cert.H` is holomorphic
  (`HamExpr.contDiffOn_eval` with `reify_nonvanishing`; `(reify lg00Ham).isSome` by `decide +kernel`). It is real
  at real points and equals the real `lg00Hc = (κ/ℓ) H₁₁∘Ψ` near every real positive-action point. So its complex
  field restricts to `hamiltonianVectorField lg00Hc` (`KAM.hamiltonianVectorField_eq_of_real`).
- **Step 2: the invariance clause.** This gives `D(Re K∞)(x)(s∞ ω*) = X_{lg00Hc}(Re K∞ x)`.
- **Step 3: the transport identity.** `lg00_transport : DΨ(p) X_{lg00Hc}(p) = (2πκ) • lg00H11Field (Ψ p)` is proved
  without differential forms, as follows:
  - the explicit derivative `lg00dPsi`, obtained from line derivatives and the uniqueness of derivatives;
  - an abstract identity for any linear form `g`: `dX_k = −2πℓ E_k` and `dY_k = 2πℓ G_k` (from
    `cos² + sin² = 1` and `(ℓ/ρ_k) ρ_k = ℓ`);
  - `Q⁻ᵀQᵀ = 1`, four exact rational equalities.
- **Step 4: the chain rule.** The curve `u ↦ θ + (u s∞/(2πκ)) ω*` then gives `d/du L = lg00H11Field(L)`.

The corollary uses conjunct 2 of `h` (the torus and the window). For conjunct 1 it uses the proved
`lg00_ham_identity` instead of `h.1`; the two have the same statement.

## Checks and output

- Targeted build:
  `nice -n 5 lake build KAM.LG00Cert.Physical.Orbits` (it builds all eight modules), then
  `Build completed successfully (3367 jobs)`.
- Per module, `lake env lean <file>` produced no warnings and no errors. Times and peak RSS from
  `/usr/bin/time -f "%e s, %M KB"`:

  | Module | Time | Peak RSS |
  |---|---:|---:|
  | Defs | 2.20 s | 1.74 GB |
  | Poly | 1.58 s | 1.04 GB |
  | Reify | 2.33 s | 1.82 GB |
  | HamIdentity | 4.70 s | 2.35 GB |
  | Positivity | 2.44 s | 1.83 GB |
  | Chart | 2.53 s | 1.80 GB |
  | Transport | 2.70 s | 1.84 GB |
  | Orbits | 2.37 s | 1.86 GB |

  Most of each time is loading imports. The kernel check in `HamIdentity` reported 6.2 s inside `lake build`. No
  process exceeded 2.4 GB. No `Data/**`, `Kernel/**` or `kernel-tests/` module was rebuilt; all imports were
  prebuilt.
- `#print axioms` (scratch file, deleted):
  ```
  'KAM.LG00Cert.lg00_ham_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.LG00Cert.lg00_positive_actions' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.LG00Cert.lg00_realRestriction_mem_positivePhase' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.LG00Cert.lg00_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.LG00Cert.lg00_physical_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **The hypothesis is exactly `lg00_kamTorus`'s statement.** A scratch file outside the repository imported
  `KAM.LG00Cert.Physical.Orbits` and the draft `KAM.LG00Cert.Main`, and elaborated without error:
  - `example := lg00_physical_orbits lg00_kamTorus`
  - `example : (lg00_kamTorus.1 : _) = lg00_ham_identity := rfl`

  The file was deleted. No repository module imports `Main`.
- **Statement check.** The corollary's text elaborated first with `sorry`, in a scratch file outside the repository
  that was then deleted. `LG00-PHYS STATEMENT READY` was printed at that point.
- **`scripts/lint_sources.sh`** exits 1. None of the failures come from the Physical files: their lines are all at
  most 100 characters, and they contain no forbidden token (`decide +kernel` is allowed; no `native_decide`).
  The remaining failures:
  - already on `lg00-cert`:
    - the draft `sorry` in `KAM/LG00Cert/Main.lean`, and the frozen-anchor guard on it;
    - `scripts/sjs/lg00cert/BallsDump.lean` (`#eval`, not a module);
    - lines over 100 characters in `Kernel/{Bridges,DecodeChunks,PartMemo,Ranges,StageTwo}.lean` and
      `Pilot/{Energy,JetBridge}.lean`;
    - the ABI stage stops on an olean missing from this worktree's snapshot
      (`KAM/Frozen/Planetary/Theorems/FixedSunPlanetaryKAM.olean`);
  - "KAM.lean is out of date": this now also lists the new `KAM/Root/LG00Cert/Physical.lean`. Rule 10 forbids me
    to edit the generated root, so the orchestrator should run `scripts/gen_root_imports.py` when merging.

## Open issues and uncertainties

- **Sign convention.** `lg00H11Field` uses LG00's orientation (ξ momentum, η position), as derived from eq. (2) in
  AUDIT-LG00-STMT-1 §3. The Lean proof shows that the certificate's flow, carried by `Ψ` at clock `2πκ`, is the flow
  of this field. That `ξ` is LG00's momentum is the audit's reading of the source, not a Lean fact.
- **What the corollary does not claim.** It does not claim that `L` is an embedding, an immersion, or Lagrangian
  (audit F3). It concerns LG00's truncated secular model (11), not the full three-body problem.
- **The window.** The corollary takes the window from `h` unchanged. With the current pilot data
  (`disp = 757000000` in `Data/Cert.lean`), the window conjunct of `lg00_kamTorus` cannot follow from the
  displacement clause. The statement handoff plans `disp = 10⁻¹⁰` for the L = 20 data. This affects only the proof
  of `lg00_kamTorus`, not this corollary.
- **`hamCheck` is tied to the current `lg00Ham` and table.** If the generator re-emits `Ham.lean` or `Coeffs*.lean`,
  the check must pass again; it is rerun automatically on build. It needs every `sqrt` node to have the form
  `√(1 + (ℓ/I_c,j) a_j)`, and no division, `exp`, `sin` or `pi` nodes.

## Suspected errata and deviations

- **Errata in LG00:** none found.
- **Deviations:** the two added conclusion conjuncts above; the use of the proved `lg00_ham_identity` in place of
  `h.1`; the new definitions `lg00Psi`, `lg00Hc`, `lg00Rho`, `lg00dX`, `lg00dY` and `lg00dPsi`, all under
  `Physical/`. The chart `lg00Psi` uses the total helpers; on `lg00PositivePhase` it is `lg00Chart`
  (`lg00Psi_eq_lg00Chart`, `rfl`).
