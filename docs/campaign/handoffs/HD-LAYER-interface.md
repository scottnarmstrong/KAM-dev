# HD-LAYER ↔ HD11964-P2B: the data the cell check needs (for the orchestrator to relay)

kamx-hd-layer, branch `hd-layer`, 1 November 2026. This answers the orchestrator's question of 22:2x UTC. It concerns
the χ₁, χ₂ producer that kamx-hd11964 is writing, and the five term bounds of `chartRate_approxIntegral₂`
(`hd11964-p2` `3ca3c132`).

## 1. One global χ_j, not per-cell fits (a requirement of the bridge)

The bridge applies the mean value inequality along one trajectory, which crosses cells. So `F_i`, and with it
`χ₁` and `χ₂`, must be **one function** on an open `O ⊇ region D.d` (`ContDiffOn ℝ ∞`). It must also be invariant
under the common rotation, for the cover modulo rotation. Two producer forms satisfy this:

- **(a) Globally polynomial in the slow variables** (recommended for the prototype). `χ_j` is a trigonometric
  polynomial in `(λ_c, λ_b)` whose coefficients are polynomials in `(Λ, ξ, η)` about one global centre. It is entire,
  so smooth everywhere. Each cell's Taylor × Fourier model is then an *exact* re-expansion with radius `0`, and the
  `u`-derivatives and `D_k` (the ramp) of the model are exact.
  - The price: the homological equations hold only up to the polynomial approximation. `r₁ = P − {χ₁, h}` then
    contains that error, not only the Fourier tail. Its `D_k` must stay ≲ `a₁`, i.e. `≈ 10⁻¹⁰/μ ≈ 2·10⁻⁷` relative
    at the 10³ yr rung.
- **(b) Defined by exact projections** (design §6.1, the gate's `F`). `χ_j` is not a polynomial. Each cell then
  needs a model **with a remainder** on a polydisc **larger than the cell** (design §8: twice the cell), so that the
  `u`-derivatives inside the brackets get a Cauchy remainder.
  - The layer has no Cauchy lemma for `u`-derivatives yet. It is about 150 lines.

Owner or orchestrator question: (a) or (b)? The data format below covers both.

## 2. The data format (one JSON file per cell)

The schema extends `applications/hd11964/scripts/tf_cell.py`'s output. Everything is exact: integers or rationals
as strings.

```
{
 "cell":  {"centre": {"Lam_c": q, "Lam_b": q, "xi_c": q, "eta_c": q, "xi_b": q, "eta_b": q},
           "h":      {"Lam_c": q, "Lam_b": q, "xi_c": q, "eta_c": q, "xi_b": q, "eta_b": q},
           "vars":   ["dLam_c", "dLam_b", "dxi_c", "deta_c", "dxi_b", "deta_b"]},
 "FB": 200,                      # coefficients are integers at scale 2^FB (>= 128 bits after the 2^-128 rounding)
 "K": [Kc, Kb],                  # Fourier box |k_c| <= Kc, |k_b| <= Kb (the gate: Kc 40..140 with e_c, Kb 20)
 "D": 4,                         # Taylor degree in u (one more than the order-2 bracket degree 3: the brackets
                                 #   differentiate once in the slow variables)
 "mons": [[m1..m6], ...],        # graded order: degree ascending, then exponent tuples descending
                                 #   (`mons(6, D)` in applications/hd11964/scripts/tf_slice.py)
 "chi1": {"m1,..,m6": [[k_c, k_b, re, im], ...], ...},   # complex coefficient of u^m e^{i(k_c λ_c + k_b λ_b)},
 "chi2": { ... },                                          #   u = (x - centre)/h; nonzero entries only
 "rem":  {"chi1": q, "chi2": q,  # (b) only: sup |χ_j - model| on T_rho x D(2) (2 = the doubled polydisc), 0 for (a)
          "rho": q}              # the strip half-width in θ = λ/2π (the slice used 1/1000)
}
```

- **Conventions.** Characters `e^{2πi k·θ}` with `θ = λ/2π`, i.e. `e^{i k·λ}`. The angles are `(λ_c, λ_b)`, in the
  LP chart's order (planet `c` = index 0). The slow variables are those of the chart `w = ((λ, ξ), (Λ, η))`.
- **Real functions.** The Hermitian half `k_c > 0`, or `k_c = 0` with `k_b ≥ 0`, suffices; the producer may also
  give both halves.
- **The perturbation.** `P = μ f ∘ Ψ` and the frequencies `ω(Λ)` come from the cell's own chart and pair-function
  models, on the kamx-hd-layer side (`tf_cell.py`, `tf_slice.py`). They are not part of the χ data.

## 3. What the layer computes from it, per cell (each a Taylor × Fourier model plus `tfBoundOk`)

| term | built from | layer primitives |
|---|---|---|
| `D_k χ_j` | the χ_j model | ramp (`pcRamp`, list walk, built; the closed-form masked ramp is designed only) |
| `{a, b}` | first derivatives of `a`, `b` in all 8 chart directions | ramps (angles); `u`-coefficient shifts × `1/h` (slow variables; exact on polynomials) |
| `r₁ = P − {χ₁, h}` | `P` (pair function: built and measured), `{χ₁, h} = ω(Λ)·∂_λ χ₁` | products, ramps, the `ω(Λ)` Taylor model |
| `r₂ = {P − ½{χ₁, h}, χ₁} − {χ₂, h}` | as above | as above |
| `a₁..a₅` (`η = a₁ + a₂ + a₃ + a₄ + a₅/2`) and `lo ≤ F − Λ ≤ hi` | the five terms and `D_k χ₁ + D_k χ₂ − ½{D_k χ₁, χ₁}` | `tfBoundOk` (`pairCellOk`-style assembly) |

Kernel cost: the measured slice (`HD-LAYER.md`) prices one two-angle truncated product. The five terms of
order 2 are the census's 98 products and 10.4k pair products per cell.

## 4. Update (23:15 UTC): kamx-hd11964's generators and the χ* requirement

- **Data received.** `HD11964-PROD` (`hd11964-p2` `397bed61`) writes `~/kam-data/hd11964/prod2/generators-cell-ec06.json.gz`.
  - It holds `χ₁` (degree 4, 210 monomials) and `χ₂` (degree 3, 84 monomials), at 2^-184 fixed point, stored as
    integers at scale 2^-160.
  - Keys are exponent tuples and modes `(k_c, k_b)` on the half plane.
  - `load_box(path, 'chi1', P=128)` expands a generator onto `tf_slice.py`'s node layout.
  - This is the format of §2, up to key spelling. It is accepted as is.
- **Form (b) is chosen.** The certified generators are the exact `χ* = Π_S P/(i k·ω)`. The cell check must enclose
  `χ*` (centre polynomial plus remainder), not take the degree-4 polynomial as `χ`. Its degree-5 part
  (`8.6·10⁻⁷`) would swamp the `~10⁻⁹` target.
  - On the layer's side this needs the Taylor remainder of `χ*` on a polydisc larger than the cell.
  - It also needs the `u`-derivative Cauchy lemma for the brackets. **Not built** (≈ 150 lines).
  - The remainder of `χ*` itself must come from a certified source: the homological residual against the
    model of `P`, divided by the smallest divisor (design §6.3, "the homological witness"). That needs the ramp
    (built, list-walk form) and the `ω(Λ)` Taylor model (not built).
- **The cell.** kamx-hd11964 finds the slice's cell (`ξ_c = 0.1514`, radii `0.03 / 0.015` in `ξ_c, η_c`) too wide
  for degree-3 models of the order-2 terms, and partly outside `R(d)`. Their interior worst cell is `ξ_c ≈ 0.149`,
  radius `≤ 0.006`, with `K_c ≈ 80`. The layer measures that cell too (`tf_cell.py --ec=0.5915 --Kc=80
  --h_xc=3/500 --h_ec=3/500`); see `HD-LAYER.md`.

## 5. Update (02:50 UTC): the region-fitted cells (HD11964-CELLS)

The cell format, as kamx-hd11964 should state the cover lemma: see `HD-LAYER.md`, "The cell format".
- Data in the cell variables `u` (`x = c_k + M_k u`, `|u_j| ≤ 1`). `M_k` is diagonal except an exact rational
  rotation `R(cos, sin) diag(h_ξb, h_ηb)` in `(ξ_b, η_b)`.
- The `u` order is `(Λ_c, Λ_b, ξ_c, η_c, ξ_b, η_b)`.
- Lean: `cellMap`, `TFModel.bound_of_cellMap` and `TFModel.bound_of_cell` in `PackedTF/Assembly.lean`.
- `tf_cell.py --rot_b=cos,sin` produces the chart data in such a cell. The generators must be expanded through the
  same `c_k`, `M_k`.
