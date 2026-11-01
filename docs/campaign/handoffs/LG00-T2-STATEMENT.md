# LG00-T2: the exact statements of the two torus theorems

Package `applications/lg00` (branch `lg00-app`), modules `LG00.TP.Main` (T′, the lower torus) and `LG00.TPP.Main`
(T″, the upper torus), namespaces `LG00.TP`, `LG00.TPP`. Both are the audited form of `lg00_kamTorus` (LG00-CERT-T1,
AUDIT-LG00-STMT-1 and AUDIT-LG00-PROOF-1) with three changes: (a) the energy level is pinned by a new conjunct to
LG00's Table 3 energy, `E₀ = (κ/ℓ) H₁₁(Table 3)` exactly; (b) T″ uses LG00's `Γ″` (ratio `r″ = rPP`, centre
`ω₂″`) and its eq. (51) window; (c) the certificate's ray scalar is `s = s₀ λ*` (the torus solved on `E*`), while
the window keeps the literal `s₀ = 1000001/1000000` (the physical frequency is `(s∞/s₀) ω₂,centre`). Both typecheck
for a generic certificate (`.drafts/StmtCheck.lean`, not committed), and conjuncts 1 and 3 are, definitionally,
LG00-CONF's `LG00TorusStatement c ω lg00Window_X` (`⟨h.1, h.2.2⟩`).

## T′ (`LG00.TP.lg00_kamTorus`)

```lean
theorem lg00_kamTorus :
    (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧
    lg00Cert.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ ∧
    ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),
      lg00TorusWith lg00Cert lg00OmegaStar Kinf sinf ∧
      |1 + (sinf / ((1000001 / 1000000 : ℚ) : ℝ)) * (-0.000259234375151694060 : ℝ) /
        0.000259234375151694060| ≤ 5e-10
```

## T″ (`LG00.TPP.lg00_kamTorus`)

```lean
theorem lg00_kamTorus :
    (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧
    lg00Cert.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ ∧
    ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),
      lg00TorusWith lg00Cert lg00OmegaStarPP Kinf sinf ∧
      |1 + (sinf / ((1000001 / 1000000 : ℚ) : ℝ)) * (-0.00025790797112834715 : ℝ) /
        0.00025790797112834715| ≤ 5e-10
```

Plus, for LG00-CONF's assembly, `lg00_kamTorusStatement : LG00TorusStatement lg00Cert lg00OmegaStar lg00WindowTP`
(resp. `lg00OmegaStarPP`, `lg00WindowTPP`) `:= ⟨lg00_kamTorus.1, lg00_kamTorus.2.2⟩`, and the confinement checks
under LG00-CONF section 7's names (`lg00ConfData`, `conf_*`, `LG00.lg00ConfBox`, `LG00.conf_box`, `LG00.conf_common`).

## The definitions the statements use

| Name | Where | Meaning |
|---|---|---|
| `lg00Cert` | `LG00.<X>.Data.Cert` (generated) | the certificate (`TorusCertificate 2 LGF`), `ham := lg00Ham` (shared chart) |
| `lg00Act`, `lg00Xi`, `lg00Eta`, `lg00H11`, `lg00Kappa`, `lg00Ell` | `LG00/Model.lean` | as audited in T1 (the chart Ψ, LG00's (11), κ = 160000, ℓ = 3/1000) |
| `lg00EStarQ` | `LG00/Confinement/InitialPoint.lean` (LG00-CONF) | `H₁₁(Table 3)` evaluated in ℚ (the page-8 decimals; ≈ −1.6986715764625·10⁻⁷, inside LG00's (52)) |
| `lg00OmegaStar` | `LG00/Model.lean` | `(κ ω₂′/s₀)(r′, 1)`, as audited in T1 |
| `lg00OmegaStarPP` | `LG00/Model.lean` (new) | `(κ ω₂″/s₀)(r″, 1) = (−5158159422566943/125000125000000)(rPP, 1)`, `ω₂″ = −0.00025790797112834715`, `rPP = (19011945873543 − √5)/33685634671322` (`LG00/Frequency.lean`, LG00's Γ″ ratio, `isDiophantine_rPP`) |
| `lg00TorusWith` | `LG00/Model.lean` | the landed `CertifiedTorus` body with its witnesses named, as audited in T1 (energy level `E₀ = c.params.E0`) |

The windows are LG00's eq. (51) (page image p. 22): `1 + ω₂/0.000259234375151694060 ∈ [−5·10⁻¹⁰, 5·10⁻¹⁰]` for `Γ′`,
`1 + ω₂/0.00025790797112834715 ∈ [−5·10⁻¹⁰, 5·10⁻¹⁰]` for `Γ″`, with `ω₂ = (s∞/s₀) ω₂,centre`.

## How they are proved (plan)

- Conjunct 1: `lg00Ham_identity : IsLG00Ham lg00Ham.eval` (`LG00/Physical/HamIdentity.lean`, built) with `lg00Cert.H =
  lg00Ham.eval` by `rfl`.
- Conjunct 2: `decide +kernel` (`checkEnergyLevel`).
- Conjunct 3: `checkTorusCertificateV2_sound routeV2AllS lg00_check lg00_freqEncloses lg00_diophantine` through
  `lg00_certifiedTorus_iff`, where `lg00_check : checkTorusCertificateV2 routeV2AllS lg00Cert (Sum.inr lg00RW)` is the
  kernel check at route A refined with the certified sign-tolerant sharp sites (kp = 4; `routeARefinedS`, branch
  v2-sites); the window from the displacement clause: `|s∞ − s₀| ≤ disp/|ω*₂| + |s − s₀|`.
- Data (L = 18, 128 bits): T′ `s − s₀ ≈ 4.4·10⁻¹⁴·s₀`, err 7.2·10⁻¹⁶, margin 173× (V2-SITES-SIGN, kp = 4); T″
  `s − s₀ ≈ 7.1·10⁻¹⁴·s₀`, err 6.56·10⁻¹⁶, margin 15.9×; `disp = 10⁻¹⁰` for both (≥ the required 1.57·10⁻¹¹), so
  `|s∞/s₀ − 1| ≤ 2.5·10⁻¹² + 7.1·10⁻¹⁴`, far inside the window.
