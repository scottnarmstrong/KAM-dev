# LG00 confinement

Kernel-checked KAM tori of Locatelli–Giorgilli's secular Sun–Jupiter–Saturn model, and the confinement of the
Table 3 orbit between two of them, in Lean 4.

Scott Armstrong (CNRS, Sorbonne Université, Courant Institute) and Zohar Komargodski (Simons Center for Geometry and
Physics, Stony Brook University).

## The result

Locatelli and Giorgilli [LG00] study the secular motion of Jupiter and Saturn through a polynomial Hamiltonian, their
secular model (11): averaged over the fast angles, expanded to order 6 in the eccentricities, with the coefficients
printed in their Appendix A. Their Theorem 1, proved with computer-assisted estimates for a Birkhoff-normalized form
of this model truncated at order 70 (their (19)), states that the orbit with the initial data of Jupiter and Saturn
is confined between two invariant tori `T′` and `T″` of the same energy. This repository proves a version of that
theorem for the model (11) itself, with every estimate checked by Lean's kernel:

**Theorem** (`LG00.Confinement.lg00_confinement`). For LG00's secular Hamiltonian (11) and the initial point of their
Table 3:

1. the solution of Hamilton's equations through the initial point exists for all time and is unique, keeps its
   energy, and keeps its two normal-mode actions in explicit intervals;
2. there are two KAM tori `T′` and `T″` on that energy level, with frequencies in LG00's windows around their
   frequency directions `Γ′` and `Γ″` (their eq. (51)), and both are graphs over the angles;
3. at every time, in the chart of the tori's certificates, the orbit's action `a₁` lies strictly above `T′`'s and
   strictly below `T″`'s, over the orbit's own angle.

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

The two tori are theorems of their own, `LG00.TP.lg00_kamTorus` (`T′`) and `LG00.TPP.lg00_kamTorus` (`T″`): each
certificate's Hamiltonian is (11) in the chart, its energy is the Table 3 energy exactly, and it carries a KAM torus
whose frequency lies in LG00's window. Their statements, the definitions every statement uses and their
correspondence with [LG00] are in [`docs/STATEMENT.md`](docs/STATEMENT.md).

All three theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

**Scope.** The theorem is about LG00's secular model (11), with the printed coefficients of their Appendix A and the
printed Table 3 point read as exact rational numbers. It is not a statement about the full three-body problem, about
LG00's normalized Hamiltonian (19), or about the actual motion of Jupiter and Saturn in the Solar System.

The model (11), its initial point, the frequency windows `Γ′`, `Γ″` and the strategy of trapping the orbit between
two tori of its energy surface are Locatelli and Giorgilli's [LG00].

## How it is proved

- The KAM library [KAM-dev](https://github.com/scottnarmstrong/KAM-dev/tree/617c5ddb0b3ade0d488818b4fbb0a1c890fc1042)
  (commit `617c5ddb0b3ade0d488818b4fbb0a1c890fc1042`, pinned in `lakefile.lean` and `lake-manifest.json`) proves
  that a torus certificate passing its check yields a KAM torus of the certificate's Hamiltonian, and provides the
  checks.
- Each torus has a certificate (`LG00/TP/Data/Cert.lean`, `LG00/TPP/Data/Cert.lean`): the Hamiltonian's program, its
  domain, the approximate torus, the reference frequency and the data the checks read. The check of each certificate
  is decided in Lean's kernel in parts: static checks, Hamiltonian bounds, the embedding, the jet of the Hamiltonian
  along the torus (the chains of `LG00Chains`), the Gram and torsion inverses, frame bounds, and certified sharp
  sites. These modules are generated, and checked like any other module.
- Theorem 1 combines the two tori with a barrier argument in the certificate's chart: on the energy level inside an
  action box, the orbit cannot cross a torus that is a graph over the angles.

The certificates leave two data fields empty that no statement or check here reads (multiplication advice and
arithmetic witnesses). The opt-in library `LG00Audit` contains the complete certificates, proves by `rfl` that every
other field agrees, and states the three theorems about them.

**What is trusted.** Lean's kernel checks every proof, including every certificate check, which is decided by
`decide +kernel`: no `native_decide`, no compiled code. A reader trusts Lean's kernel; the statements in
[`docs/STATEMENT.md`](docs/STATEMENT.md) and the definitions they use, here, in KAM-dev at the pinned commit and in
Mathlib; and the transcription of LG00's Appendix A coefficients and Table 3 point. The generated modules and the
scripts in `generator/` are not trusted: a wrong certificate would fail to build.

## Building

Requirements: [elan](https://github.com/leanprover/elan) and git. The toolchain is fixed by `lean-toolchain`.

```
git clone https://github.com/scottnarmstrong/LG00-confinement.git
cd LG00-confinement
lake exe cache get                     # Mathlib's compiled files
lake build                             # the KAM-dev modules it needs, then this package
lake env lean scripts/Axioms.lean      # the axioms of the three theorems
```

Optional, the complete certificates (it also elaborates their data):

```
lake build LG00Audit
lake env lean scripts/AxiomsAudit.lean
```

Measured twice in a fresh clone, with Mathlib from its cache: `lake build` compiles 1,220 modules (436 of KAM-dev,
784 of this package) in 3.2 to 4.3 CPU-hours (the second time on a heavily loaded machine), and `lake build
LG00Audit` 552 more in 2.8 to 3.0 CPU-hours. The build needs about 17 GB of disk: 8.6 GB of dependencies with
Mathlib's cache and 8.1 GB of build outputs. We built each module under a 4 GiB memory cap, and `LG00.JetBridge`,
which needs about 6 GB (5.66 GiB measured), under 7 GiB; 91 modules, most of them jet chains, need more than 2 GiB,
and those of `LG00Audit` at most 1.2 GiB. Lake builds independent modules in parallel, so a parallel build can need
several of these amounts at once.

## Repository layout

- `LG00/Model.lean`, `LG00/Physical/`, `LG00/Frequency.lean`, `LG00/Window.lean`: the model (11), the chart, the
  frequencies and windows.
- `LG00/TP/`, `LG00/TPP/`: the certificates of `T′` and `T″` and their proofs; `Main.lean` holds each torus theorem.
- `LG00Chains/`: the jet chains of both tori.
- `LG00/Box/`, `LG00/Confinement/`: the action box and the confinement argument; `Theorem1.lean` holds Theorem 1.
- `LG00Audit/`: the complete certificates (opt-in).
- `generator/`: the scripts and inputs that regenerate the jet chains, the packed modules and the assembled modules
  (432 modules), and a check that the regenerated code is identical to the repository's
  ([`generator/README.md`](generator/README.md)). The certificate data, the ball and disc passes and the final facts
  are shipped as generated; the program that produced them is not part of this repository.
- `docs/`: the statements and the errata and deviations.

Generated data. The certificate data, the ball and disc passes, the final facts, the jet chains and the packed
modules are generated (see [`generator/README.md`](generator/README.md) for which of them it regenerates). The style
limits of the hand-written modules (lines of at most 100 characters, files of at most 1,500 lines) do not apply to
them: the 94 ledger modules of the jet chains (`LG00Chains/<T>/Jet/<S>/Led*.lean`) have up to 126,000 lines of
numeric literals each.

## Errata and deviations

| source | errata | deviations |
|---|---:|---:|
| [LG00] | 0 | 3 |

The three deviations: the theorem is about the secular model (11) with the Table 3 point, while [LG00]'s Theorem 1 is
stated for their normalized Hamiltonian (19) with the Table 4 point; the region between the tori is stated in the
certificates' chart rather than in their Kolmogorov coordinates; and each torus is certified directly on the exact
energy level, rather than obtained from tori on whole frequency segments by continuity of the energy. See
[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md).

## Reference

[LG00] U. Locatelli, A. Giorgilli, *Invariant tori in the secular motions of the three-body planetary systems*,
Celest. Mech. Dyn. Astron. 78 (2000) 47–74, doi:[10.1023/A:1011139523256](https://doi.org/10.1023/A:1011139523256).

## Funding

Funded by the European Research Council (ERC), grant agreement No. 101200828.

## License

Apache 2.0 (`LICENSE`).
