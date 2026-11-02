# Errata and deviations

Source: [LG00] U. Locatelli, A. Giorgilli, *Invariant tori in the secular motions of the three-body planetary
systems*, Celest. Mech. Dyn. Astron. 78 (2000) 47–74, doi:[10.1023/A:1011139523256](https://doi.org/10.1023/A:1011139523256).
Locations are given by section, equation and table numbers. Errata are defects of the source; deviations are
deliberate differences of the Lean statements from it.

| source | errata | deviations |
|---|---:|---:|
| [LG00] | 0 | 3 |

## Errata

None: no statement of [LG00] used here was found to be wrong.

## Deviations

1. **The model.** [LG00]'s Theorem 1 is stated for their Hamiltonian (19), Birkhoff-normalized and truncated at
   order 70, with the initial data of their Table 4 (Sect. 1, the remark after Theorem 1; the energy interval (52)
   refers to (19) truncated at `s = 35`, Sect. 4.3). The theorems here are about the secular model (11) and the
   initial point of their Table 3 (Sect. 2.2), in which both tori are certified. (19) is obtained from (11) by the
   canonical transformations of their Sect. 3.1 with series truncated at order 70; up to that change of
   coordinates, the two models differ by the truncation remainders. The energy
   `E* = H₁₁(Table 3) ≈ −1.6986715764625·10⁻⁷` (exactly the rational `lg00EStarQ` in Lean) lies in their
   interval (52).
2. **The region between the tori.** LG00 order the orbit and the tori by the Kolmogorov coordinate `P′₁` (resp.
   `P″₁`) on the energy surface (end of Sect. 4.3); here they are ordered by the chart action `a₁` over the same
   angle, in the certificates' chart `Ψ`. Both say that the orbit lies between the two tori on its energy surface.
3. **Proof route.** LG00 prove the existence of the tori for whole frequency segments `Γ′`, `Γ″` with Kolmogorov's
   normalization and iterated estimates in interval arithmetic, and obtain the tori of energy `E` from the
   continuity of the energy along each segment (Sects. 1 and 4.3). Here each torus is certified directly on the
   exact energy level `E₀ = (κ/ℓ) E*` by a certificate checked in Lean's kernel (KAM-dev's a-posteriori KAM
   theorem), with its frequency proved to lie in the window of (51).

## Conventions

The coefficients of (11) printed in Appendix A and the values of Table 3 are read as exact rational numbers.

## Outside scope

The theorems are not statements about the full three-body problem, about LG00's normalized Hamiltonian (19), or
about the actual motion of Jupiter and Saturn in the Solar System.
