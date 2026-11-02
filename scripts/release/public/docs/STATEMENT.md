# The statements

This file gives the three main theorems of the repository verbatim, the definitions they use, and how each binder
corresponds to [LG00] (U. Locatelli, A. Giorgilli, *Invariant tori in the secular motions of the three-body
planetary systems*, Celest. Mech. Dyn. Astron. 78 (2000) 47–74).

## Theorem 1 for the model (11): `LG00.Confinement.lg00_confinement`

Module `LG00/Confinement/Theorem1.lean`.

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

In words:

1. both certificates' Hamiltonians are LG00's secular Hamiltonian (11) in the certificate's chart, scaled by `κ/ℓ`
   (`IsLG00Ham`), and both certified energy levels are the energy of the Table 3 point, `E₀ = (κ/ℓ) H₁₁(Table 3)`;
2. the solution `z` of Hamilton's equations of (11) (`lg00H11Field`) through the Table 3 point exists for all time,
   and every local solution through that point is a restriction of it;
3. `z` keeps its energy, and its normal-mode actions stay in the intervals of the action box `lg00ConfBox`;
4. the certified KAM tori `T′` (certificate `LG00.TP.lg00Cert`, frequency `s₁ ω*′` in LG00's window around `Γ′`) and
   `T″` (`LG00.TPP.lg00Cert`, window around `Γ″`) are graphs over the angles;
5. at every time, in the certificate's chart (`lg00Psi`, on the region `lg00PositivePhase`), the orbit's action `a₁`
   lies strictly above `T′`'s and strictly below `T″`'s over the orbit's own angle.

## The torus theorems: `LG00.TP.lg00_kamTorus` (T′) and `LG00.TPP.lg00_kamTorus` (T″)

Modules `LG00/TP/Main.lean`, `LG00/TPP/Main.lean`.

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

(the first in namespace `LG00.TP`, the second in `LG00.TPP`, both read under
`open KAM KAM.Certificate LG00 LG00.Confinement KAM.CertificateSharp.V2`). In words: the certificate's Hamiltonian is (11) in the
chart; its energy level is the Table 3 energy, exactly; and there is a KAM torus `K∞` of the certificate's
Hamiltonian on that level, with frequency `s∞ ω*`, such that the physical frequency `ω₂ = (s∞/s₀) ω₂,centre`
(`s₀ = 1 + 10⁻⁶`) lies in LG00's window (51): `|1 + ω₂/0.000259234375151694060| ≤ 5·10⁻¹⁰` for `Γ′`,
`|1 + ω₂/0.00025790797112834715| ≤ 5·10⁻¹⁰` for `Γ″`.

## The definitions the statements use

| name | module | meaning |
|---|---|---|
| `lg00H11`, `lg00H11Field` | `LG00/Model.lean`, `LG00/Physical/Defs.lean` | LG00's secular Hamiltonian (11) (coefficient table of their Appendix A, verbatim) and its Hamiltonian vector field |
| `lg00Act`, `lg00Xi`, `lg00Eta`, `lg00Kappa`, `lg00Ell`, `lg00Ic`, `lg00PositivePhase`; `lg00Psi` | `LG00/Model.lean`; `LG00/Physical/Chart.lean` | the certificate's chart `Ψ` (reference actions `I_c`, scales `κ = 160000`, `ℓ = 3/1000`) |
| `IsLG00Ham` | `LG00/Confinement/Facts.lean` | a Hamiltonian is `(κ/ℓ) H₁₁ ∘ Ψ` |
| `lg00Table3`, `lg00EStarQ` | `LG00/Confinement/InitialPoint.lean` | LG00's Table 3 point (Sect. 2.2) and its energy `H₁₁(Table 3) ≈ −1.6986715764625·10⁻⁷`, inside LG00's (52) |
| `lg00OmegaStar`, `lg00OmegaStarPP` | `LG00/Model.lean` | the reference frequencies `(κ ω₂/s₀)(r, 1)` on LG00's directions `Γ′` (ratio `r′`) and `Γ″` (ratio `r″`), eq. (51) |
| `lg00TorusWith` | `LG00/Model.lean` | the certified KAM torus of the KAM library (`CertifiedTorus`), with its embedding `K∞` and frequency scalar `s∞` named |
| `lg00WindowTP`, `lg00WindowTPP` | `LG00/Confinement/Main.lean` | LG00's windows (51) around `Γ′`, `Γ″` |
| `lg00ConfBox`; `lg00NormalAction` | `LG00/Box/Data.lean`; `LG00/Confinement/InitialPoint.lean` | the action box of the orbit and the normal-mode actions |
| `LG00.TP.lg00Cert`, `LG00.TPP.lg00Cert` | `LG00/TP/Data/Cert.lean`, `LG00/TPP/Data/Cert.lean` | the two torus certificates |

From KAM-dev, at the pinned commit `617c5ddb0b3ade0d488818b4fbb0a1c890fc1042`:

| name | module | meaning |
|---|---|---|
| `TorusCertificate`, `TorusCertificate.H` | `KAM/Certificate/Defs.lean` (lines 91, 119) | the certificate format, and the Hamiltonian its program evaluates |
| `CertifiedTorus` | `KAM/Certificate/Defs.lean` (line 356) | a KAM torus of the certificate's Hamiltonian, with its frequency and energy |
| `realRestriction` | `KAM/Strip/RealRestriction.lean` (line 80) | the real torus `θ ↦ Re K(ι θ)` of a complex embedding `K` |
| `complexStrip`, `invarianceError`, `IsPrimaryOnStrip`, `IsRealOnReals` | `KAM/Frozen/Defs/ComplexStrip.lean`, `InvarianceError.lean`, `IsPrimaryOnStrip.lean`, `IsRealOnReals.lean` | the strip of complex angles, the invariance defect, and the primary and real-on-reals conditions on an embedding |

The frequency directions `(r′, 1)` and `(r″, 1)` are also proved Diophantine, with `τ = 1` and `γ = 9/40`, `7/100`
(`LG00/Frequency.lean`), and so is each certificate's reference frequency, with the certificate's own `γ`
(`lg00_diophantine`). The checks use this; it is not part of the exported statements.

## The certificates

Each certificate is a `TorusCertificate 2 LGF` (the KAM library's certificate format, with 128-bit fixed-point
arithmetic): the Hamiltonian's program, its domain, the reference frequency box, the approximate torus, the
parameters, and the data its checks read. The shipped certificates omit two fields that no statement and no check
here reads, the multiplication advice of the two model configurations and the arithmetic witnesses: they are empty.
The opt-in library `LG00Audit` contains the complete certificates (`LG00.TP.Audited.lg00Cert`,
`LG00.TPP.Audited.lg00Cert`) and proves by `rfl` that every other field agrees (`LG00Audit.TP.Fields`,
`LG00Audit.TPP.Fields`). It also states the two torus theorems and Theorem 1 about the complete certificates
(`lg00_kamTorus_audited`, `lg00_confinement_audited`), proved from the theorems above by definitional unfolding.

## How the proofs are organised

- **The torus theorems.** The KAM library's soundness theorem turns a certificate that passes its check into a
  certified KAM torus. Each check is decided in Lean's kernel, in parts: the static checks, the Hamiltonian bounds
  and the disc pass, the embedding, the jet of the Hamiltonian along the torus in packed form (the chains of
  `LG00Chains`), the Gram and torsion inverses, the frame bounds, and the certified sharp sites. The frequency facts
  (enclosure of `ω*`, Diophantine condition) and the window are separate lemmas.
- **Theorem 1.** In the certificate's chart, each torus is a graph over the angles, and the orbit cannot cross it on
  the energy level inside the action box (uniqueness of solutions). The set of times at which the orbit lies
  strictly between the two tori and inside the box is open and closed in ℝ and contains 0, hence all of ℝ. Global existence follows
  because the orbit never leaves the box.

All theorems above depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`
(`scripts/Axioms.lean`).
