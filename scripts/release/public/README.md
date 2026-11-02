# LG00 confinement

Kernel-checked KAM tori of Locatelli–Giorgilli's secular Sun–Jupiter–Saturn model, and the confinement of the
Table 3 orbit between two of them, in Lean 4.

Scott Armstrong (CNRS, Sorbonne Université, Courant Institute) and Zohar Komargodski (Simons Center for Geometry and
Physics, Stony Brook University).

## The result

Locatelli and Giorgilli [LG00] study the secular motion of Jupiter and Saturn in the planar Sun–Jupiter–Saturn
problem through a polynomial Hamiltonian, their model (11). With computer-assisted estimates, they show that the
orbit of an initial point near the real one is confined between two invariant tori `T′` and `T″` of the same energy
(their Theorem 1). This repository proves a version of that theorem for the model (11), with every estimate checked
by Lean's kernel:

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

## How it is proved

- The KAM library [KAM-dev](https://github.com/scottnarmstrong/KAM-dev) (a pinned commit) proves that a torus
  certificate passing its check yields a KAM torus of the certificate's Hamiltonian, and provides the checks.
- Each torus has a certificate (`LG00/TP/Data/Cert.lean`, `LG00/TPP/Data/Cert.lean`): the Hamiltonian's program, its
  domain, the approximate torus, the reference frequency and the data the checks read. The check of each certificate
  is decided in Lean's kernel in parts: static checks, Hamiltonian bounds, the embedding, the jet of the Hamiltonian
  along the torus (the chains of `LG00Chains`), the Gram and torsion inverses, frame bounds, and certified sharp
  sites. These modules are generated (`generator/`) and checked like any other.
- Theorem 1 combines the two tori with a barrier argument in the certificate's chart: on the energy level inside an
  action box, the orbit cannot cross a torus that is a graph over the angles.

The certificates omit two data fields that no statement or check here reads (multiplication advice and arithmetic
witnesses). The opt-in library `LG00Audit` contains the complete certificates, proves by `rfl` that every other field
agrees, and states the three theorems about them.

## Building

Requirements: [elan](https://github.com/leanprover/elan) and git. The toolchain is fixed by `lean-toolchain`.

```
git clone <repository> LG00-confinement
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

Measured in a fresh clone, one module at a time, with Mathlib from its cache: `lake build` compiles 1,220 modules
(436 of KAM-dev, 784 of this package) in about 3.2 CPU-hours, and `lake build LG00Audit` 552 more in about 2.8
CPU-hours. One Lean process needs at most 5.7 GB of memory (`LG00.JetBridge`) and at most 3.5 GB for every other
module; 91 modules, most of them jet chains, need more than 2 GB, and those of `LG00Audit` at most 0.9 GB. Lake builds
independent modules in parallel, so a parallel build can need several of these amounts at once.

## Repository layout

- `LG00/Model.lean`, `LG00/Physical/`, `LG00/Frequency.lean`, `LG00/Window.lean`: the model (11), the chart, the
  frequencies and windows.
- `LG00/TP/`, `LG00/TPP/`: the certificates of `T′` and `T″` and their proofs; `Main.lean` holds each torus theorem.
- `LG00Chains/`: the jet chains of both tori.
- `LG00/Box/`, `LG00/Confinement/`: the action box and the confinement argument; `Theorem1.lean` holds Theorem 1.
- `LG00Audit/`: the complete certificates (opt-in).
- `generator/`: the scripts and inputs that regenerate the generated modules, and a check that the regenerated
  code is identical to the repository's ([`generator/README.md`](generator/README.md)).
- `docs/`: the statements and the errata and deviations.

Generated data. The certificate data, the ball and disc passes, the final facts, the jet chains and the packed
modules are generated (see `generator/`). The style limits of the hand-written modules (lines of at most 100
characters, files of at most 1,500 lines) do not apply to them: the 94 ledger modules of the jet chains
(`LG00Chains/<T>/Jet/<S>/Led*.lean`) have up to 126,000 lines of numeric literals each.

## Errata and deviations

| source | errata | deviations |
|---|---:|---:|
| [LG00] | 0 | 2 |

The two deviations: the theorem is about the secular model (11) with the Table 3 point, while [LG00]'s Theorem 1 is
stated for their normalized Hamiltonian (19) with the Table 4 point; and the region between the tori is stated in
the certificates' chart rather than in their Kolmogorov coordinates. See
[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md).

## Reference

[LG00] U. Locatelli, A. Giorgilli, *Invariant tori in the secular motions of the three-body planetary systems*,
Celest. Mech. Dyn. Astron. 78 (2000) 47–74.

## Funding

This work was supported by the European Research Council (ERC grant No. 101200828).

## License

Apache 2.0 (`LICENSE`).
