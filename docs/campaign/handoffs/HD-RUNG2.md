# Handoff HD-RUNG2 (HD 11964, the T = 10² yr rung: forward mode, rounding fix, #47 halved, 2-cell certified rehearsal)

Worker kamx-hd-layer, branch `hd-layer`, from 3 November 2026.

**Owner decision** (Scott, about 13:10 UTC, 3 November): build the Lean for the T = 10² yr rung; decide the run later.
- **Scope.**
  - Forward-mode slow derivatives on top of the layer (design A, row 6).
  - The rounding fix: measure folding against P = 96 on one cell's blocks, then pick the cheaper one that makes
    the rounding negligible.
  - Cell #47 halved for planet b.
  - Then a **2-cell certified rehearsal** with real bounds: #46 or #47's worst sub-cell, and #49, in the `F − G`
    form at T = 10² yr.
- **Rules.**
  - Statements first, in this handoff.
  - Additive.
  - One independent audit per milestone.
  - One Lean process at a time under 4 GB (exceptions logged); heavy Python under the 8 GB cap.
  - The lemma side (remainder, Cauchy, holomorphy inputs) is coordinated with kamx-hd11964 through the
    orchestrator.
  - The full 53-cell run is a separate decision.
- **Print** `HD-RUNG2 LEAN DONE <sha>` at the rehearsal.

**Status.**
- **M0 statements: v4.** M0a has been audited twice (approve with changes, both times); v4 answers the second audit
  (table below).
- **M0b and M0c are measured.**
- **M1 has started:** `PackedTF.Wiener` and `PackedTF.WienerDeriv` are built, with standard axioms.
- The v4 draft type-checks as `Prop`s (`docs/campaign/studies/HD-RUNG2/Rung2Draft.lean.txt`, `lake env lean`
  exit 0).

## AUDIT-HD-RUNG2-M0a and the v2 changes

The audit was independent and read-only. Its verdict: **approve with changes.** The table gives each finding and
what v2 does about it. Where the audit text and v2 differ, v2 is in the draft.

| finding | v2 |
|---|---|
| **C1** `.inv`: the Neumann remainder went "into `τ`", which bounds only the off-window modes; the condition was unweighted | **Fixed** (`inv_stmt`). `N` explicit Neumann majorants `ν_m = |E|^{∗m}` (with `|E| = absAll xE + ρE`), and the uniform remainder `‖Y‖₁(τE + e₁^{N+1})/(1 − e₁)` on **every window mode**. The tail uses the weighted norm `e_w < 1`. **Consequence:** a uniform per-mode term lands on all 35k–60k window modes, so `N ≈ 6–8` is needed (`e₁ ≈ 0.003–0.02`). These are single-array convolutions, which are cheap. The square root and `exp` follow the same pattern. |
| **C2** Kepler: the Wiener-norm contraction `‖b‖_w + ‖c‖_w = 2^{q+1} e` fails at `e_c ≈ 0.65`, and `sin` is `cosh R`-Lipschitz in the Wiener algebra | **Fixed (S5 rewritten).** Newton–Kantorovich (Krawczyk) in the Wiener algebra: the candidate `x`, the residual `Φ(x)`, and the inverse witness `J ≈ (1 − ∂_φT(x))⁻¹` (`inv_stmt`, which D7 needs anyway), with `‖J Φ(x)‖ + ‖1 − J Φ'(x)‖ r + ‖J‖ C r²/2 ≤ r`, where `C` bounds `∂²_φ T` on the ball through the `exp` block. Uniqueness at real points is pointwise (`|∂_φ T| ≤ e < 1`). The unknown is the periodic `φ = F − λ`. An `exp` block (`FMaj` analogue of `cexp_of_partial`, in-window remainder) is added to S3. |
| **C3** `.mask` zeroed mode 0, while the consumer's `S` excludes it | **Fixed** (`mask_stmt`). `S = sub-box ∖ {0}`; `(1 − Π_S)` keeps the centre slot (a small centre-slot block beside `tfTailOk`). **My mirrors had the same bug** (`tf_order2m.py`, `tf_order2float.py`: `tail` zeroes `(0,0)`). It is fixed in the new mirror (M0b). HD-SLAB45's figures are re-checked there and any change is reported. |
| **C4** S7's range conjunct had no consumer glue | **Fixed.** The rate conjunct feeds `bracket_bound_of_cellBounds`. The `F − G` conjunct needs a new glue **K7** on `ReducedRange` (kamx-hd11964), and S7's sentence is corrected below. |
| **R1** specs as free parameters | **Done for the core blocks** (`MulSpec`/`mulPerMode`, `dLR_stmt` with the per-coefficient `tfDThOk` premises and the `|k_i|` majorant, `mask_stmt`, `inv_stmt`, `dUR_torusCoeff_stmt`). The `sqrt`, `exp`, Kepler and homological-witness specs follow the same pattern. They are written as `Prop`s before their milestone and audited with it. |
| **R2** the second-order ledger | **Accepted.** `∂²P` (21 pairs), `∂²χ₁` (with `∂²ω` and `(k·∂ω)²/(k·ω)³`), `∂r₁ = (1 − Π_S)∂P` (K5), and Schwarz symmetry `dUR∘dLR = dLR∘dUR` (from `RegC3`). **The 35–60 CPU-h figure is withdrawn**; M0b counts the products. |
| **R3** regularity | **Accepted** (`RegC3`): `C³` jointly on an open set of real points containing torus × closed cell. K1 and K2 ask for exactly that, with agreement with the chart on an open set. |
| **R4** one `G` for all cells | **Accepted.** `rate₂ᵢ` is defined in chart coordinates, with the global `modesHD` and `keplerFreq ν`, through the core `pb`/`dirDeriv` (`KAM/Application/LambdaDrift`, on this branch). A chain-rule lemma takes it to each cell's models. `c₀ᵢ`, `wᵢ` are per planet and shared. |
| **R5** weight `q ≥ 2` | **Accepted.** M0b measures `‖E‖_w` and the Newton constants at `q = 2`. |
| **R6** interface gaps | **K8** (`CoversReps` for #47's sub-cells) added. K3/K4 state that `homSol` is real at real points. K5 covers the masks and second order. |
| **R7** rules | The per-cell production theorems are an **opt-in application library inside `applications/hd11964`** (rule 8; to be agreed with kamx-hd11964). S7's hypotheses are only `= true` kernel checks and discharged K-lemmas. **The "about 15 more digit bits" for folding is withdrawn:** folded derivative models are chart-coordinate derivatives of size O(1)–O(10). M0b measures the largest coefficient. |
| N1–N6 | N1: v2 opens only `KAM.CertificateSharp.*`, so `KAM.character` is qualified. N2: core `cellMap`. N3, N5, N6: adopted. N4: `ν'` gets an enclosure, and the chart leaves stay at `ν`. |

## AUDIT-HD-RUNG2-M0a-v3 (focused re-audit: approve with changes) and v4

| finding | v4 |
|---|---|
| **C-A** `mul_stmt` read `ρA`, `ρB` off the window, where they were unconstrained (counterexample: negative `ρB`) | `WinArr win ρ` (nonnegative, zero off the window) for `ρA`, `ρB`, `ρC` (`MulSpec.arrs`) |
| **C-B** `Big` need not contain `Bx` | `big : Bx ∪ win ⊆ Big ∧ …` |
| **C-C** `inv_stmt`: `Big` too small for `y·E_a^m`, and the recursion read `ν_m` only on `Bx ∪ win` | `ν_{m+1} = mconv (Bx ∪ win) ν₁ ν_m`; the support premise `∀ m ≤ N, ∀ k ∉ Big, mconv Bx |Y| ν_m k = 0`; `Bx ∪ win ⊆ Big`; `WinArr` of `ρE`, `ρY` |
| **C-D** `Π_S f` was given `ℓ¹` part 0 | both halves keep `σ` |
| **C-E** the handoff's statement sections were stale, and S5 had not been rewritten | S1–S5 rewritten to v4 (below); S5 is Newton–Kantorovich |
| **R1** a self-map is not a contraction | S5 adds `Z₀ + ‖J‖ C r < 1` |
| **R2** the fixed point must be real | S5 works in the subalgebra real at real points |
| **R3** a window-array helper | `WinArr` |
| N1–N3 | `l1` dropped; `.bound` includes the polynomial part; N3 (K7 as a corollary of `range_bound_of_cellBounds` with `F' = F − reducedAction i + Λ_i`, if `reducedAction` is rotation-invariant) is passed to kamx-hd11964 |

The audit found **no conclusion-shaped hypotheses** (rule 6). It found `dLR_stmt`, `dUR_mul_stmt` and
`dUR_torusCoeff_stmt` true, and `mul_stmt` true after C-A and C-B.

## v3 of S1 (found while building M0b): the `ℓ¹` part `σ`

v2's C1 fix spread an `ℓ¹` term (the Neumann remainder, the witnesses' scalar parts, the cross terms with tails)
uniformly over the window. That multiplies it by 35k–60k window modes at every step. The first M0b run showed it:
`η ≈ 4·10⁵` on the small box.

**v3 `FMaj`** (`Rung2Draft.lean.txt`, type-checked):
- `R(·, v) = Σ_k (a_k(v) + b_k(v)) e(k·θ)`.
- The per-mode part `a` is supported on the window, with `‖a_k(v)‖ ≤ ρ k`.
- The `ℓ¹` part `b` has `Σ_k (1 + |k|₁)^q ‖b_k(v)‖ ≤ σ`, with no mode information. It absorbs the off-window
  tail, so `τ` is gone.

**The blocks.**
- Products: the cross terms go into `σ` through the submultiplicative weighted norm (`MulSpec.win_le` has no
  cross terms now).
- `.inv`: the Neumann majorants act on the per-mode part; every term with a factor from `σE`, or of order
  `> N`, gives `‖Y‖_w (σE/(1 − e_w)² + e_w^{N+1}/(1 − e_w))`.
- The witnesses: `σχ = σE / min_S |k·ω|`.
- `(1 − Π_S)` and `Π_S` keep `σ`.
- The angle derivative drops the weight order of `σ`.
- `.bound` is `Σ_win ρ + σ`.

This supersedes v2's "uniform remainder on every window mode" (C1); C1's substance stands.

## M0b (measured, float mirror): real forward mode

`applications/hd11964/scripts/tf_fwd.py`:
- the leaves' bundles to second order from degree-6 jets (`tf_cell.py --DJ=6 --R0=1`), folded into chart
  coordinates;
- the pair function by the bundle algebra (`dS = Y dr₂/2`, `dY = −Y² dS`, and their second derivatives), with
  Newton candidates and `inv` with `N = 8`;
- `ω` θ-constant;
- `χ₁` (to order 2) and `χ₂` (to order 1) by homological witnesses: the candidate by per-mode Taylor division,
  `E = Π_S rhs − (ω·D)χc`, `|E|_k / min |k·ω|`;
- their derivatives from the differentiated homological equation;
- `r₁`, `r₂` with the mode-0-keeping mask (C3);
- the brackets in chart coordinates, with no constants (folding);
- `T₁`–`T₅`, `F − Λ`;
- every product counted.

**#49** (box 363 × 43, `S` = 80 × 20; 886 s, 7.15 GB max RSS under the 8 GB cap):

| planet | `a₁` | `a₂` | `a₃` | `a₄` (poly / rem) | `a₅` (poly / rem) | **`η`** | `F − Λ` (poly / rem) |
|---|---:|---:|---:|---|---|---:|---|
| c | 6.3e-10 | 1.2e-10 | 9.9e-11 | 3.2e-10 / 2.0e-9 | 2.8e-9 / 3.1e-9 | **6.15e-9** | 3.200e-5 / 5.7e-8 |
| b | 3.3e-12 | 1.4e-12 | 3.9e-13 | 1.4e-9 / 7.5e-10 | 5.8e-10 / 6.0e-10 | **2.71e-9** | 8.528e-5 / 3.0e-7 |

What the table says:
- **Against the emulated forward mode** (HD-SLAB45, #49: 1.54e-7 / 1.57e-7), η is **25× / 58× smaller**. The
  remainders are now about the size of the polynomial parts. kamx-hd11964's float term-by-term `η_c` is 1.98e-9.
- **Margins at 10² yr** (2.4e-6): **390× / 890×**.
- **Against 2.7e-7** (the 10³-yr budget): **44× / 100×** on #49 [mm]. Whether the 10³-yr rung becomes feasible
  on the current cover is the owner's question, once the remaining cells are mirrored.
- **The emulation was pessimistic.** Its `(D + 2)·rel·|∂A|` rule overstated the derivative remainders by one to
  two orders.

**Cost.**
- The program is **784 box × box products and 90 θ-constant products**, against 72 products in the rehearsed
  program.
- Order-2 bundle products dominate: one is 1 + 12 + 84 products.
- From the rehearsal's #49 unit costs (13.9 CPU-h for the 72-product program, linear blocks included):
  **about 150–180 CPU-h per cell [e]**, so about 300–350 CPU-h for the 2-cell rehearsal, roughly two weeks at one
  Lean process at a time.
- **Reduction to test next (M0b):** most products output second-derivative entries. With these margins those
  entries can be degree-≤ 1 Taylor models with the rest in their majorants: output monomials 7 instead of 84, about
  9× cheaper per product, and an estimated 4–5× on the program. The mirror measures what that costs in `η`.

**The rehearsal candidates** (same tool, `S` = 80 × 20; 8–17 min each, ≤ 7.15 GB):

| cell | `η_c` | `η_b` | `a₄`, `a₅` (c) | `F − Λ` (c / b) | margin 2.4e-6 (c / b) | margin 2.7e-7 (c / b) |
|---|---:|---:|---|---|---:|---:|
| #49 | 6.15e-9 | 2.71e-9 | 2.4e-9, 5.9e-9 | 3.21e-5 / 8.56e-5 | 390 / 885 | 44 / 100 |
| #46 | 1.01e-8 | 4.72e-9 | 4.7e-9, 1.0e-8 | 3.22e-5 / 1.39e-4 | 237 / 509 | 27 / 57 |
| **#47** (as it is) | 1.04e-8 | 4.89e-9 | 4.9e-9, 1.0e-8 | 3.21e-5 / 1.23e-4 | **232 / 491** | 26 / 55 |
| s22 (#47 halved, worst) | 8.01e-9 | 2.93e-9 | 3.6e-9, 8.2e-9 | 3.14e-5 / 1.02e-4 | 300 / 818 | 34 / 92 |

**Consequences (for the owner, through the orchestrator):**
- **#47 needs no halving under real forward mode.** Its 1.93× was an artefact of the emulation. The owner's scope
  asks for "#47 halved"; I keep it in the plan until the owner rules. Recommendation: drop the halving, and with
  it K8.
- **The rehearsal cells.** The owner allowed "#46 or #47's worst sub-cell". I take **#46** (with #49). It needs no
  sub-cell plumbing, and it is the tighter of the two (237× against s22's 300×).
- **The 10³-yr rung.** Every candidate is ≥ 26× under 2.7e-7 [mm]. On these cells the rate fits the 10³-yr
  budget, but the `F − G` widths and the remaining cells decide the full cover. That is a question for the owner
  and kamx-hd11964.

**Second-derivative entries at Taylor degree 1** (`--deg2=1`, full size): η grows **3.2–4.0×**.

| cell | `η` (deg2 = 3 → 1) | margin 2.4e-6 | margin 2.7e-7 |
|---|---|---:|---:|
| #49 c / b | 6.1e-9 → 2.4e-8 / 2.7e-9 → 8.7e-9 | 99 / 277 | 11 / 31 |
| #46 c / b | 1.0e-8 → 3.6e-8 / 4.7e-9 → 1.6e-8 | 66 / 153 | 7 / 17 |

- **The cost** [e]. 345 of the 784 box products output second-derivative entries. At degree 1 these have 7 output
  coefficients (instead of 84) and about 13 pairs (instead of 455), so they are about 12× cheaper. With the
  χ-products on the S-box, the rehearsal's program is about 300 product-equivalents: **about 50–60 CPU-h per cell
  at #49**.
- **The choice for the 10² yr rehearsal: `deg2 = 1`.** The degree is a producer parameter; the Lean layer is
  generic in the monomial list. A 10³-yr run would use `deg2 = 3`.

**HD-SLAB45 note (C3).** The emulated mirrors (`tf_order2m.py`, `tf_order2float.py`) zeroed mode 0 in `(1 − Π_S)`.
This affects their `G₂` (its majorant and `w₂`) and `r₂`. Their figures are superseded for design by M0b; the bug
is kept in those tools, marked here.

## M0c (measured): the rounding fix is **folding**

- **Effect.** Float mirror, `--fwd-slow`, emulated rounding (`--round=P`: `2^-P` per nonzero coefficient, a
  base radius 8–25× the packed one, so conservative):

  | cell | none | P = 64 | P = 64 folded | P = 96 | P = 96 folded |
  |---|---:|---:|---:|---:|---:|
  | #49 `η_c` | 1.539e-7 | 2.25e-5 (×146) | **1.556e-7 (+1.1%)** | 1.539e-7 | 1.539e-7 |
  | #49 `η_b` | 1.574e-7 | 3.75e-6 | 1.577e-7 | 1.574e-7 | 1.574e-7 |
  | #46 `η_c` | 3.973e-7 | 6.45e-6 | **3.987e-7 (+0.35%)** | 3.973e-7 | 3.973e-7 |
  | #46 `η_b` | 8.109e-7 | 1.83e-6 | 8.111e-7 | 8.109e-7 | 8.109e-7 |

  Both options make the rounding negligible.
- **Cost.**
  - P = 96 needs **288-bit** slots, not 256. The reduce's window slots must hold a product of two digits, about
    `2 lb + 16` bits with `lb ≈ P + 6`; at 256 bits `j_red_w` fails its load check.
  - At #49's window, 725 × 85 × 288 = 17.7 Mbit, which **breaks the 2²⁴-bit numeral cap**.
  - Measured on #28 (production tree at `--P=96 --lb=102 --width=288`, the same modules as the 224-bit receipts,
    one at a time under the 4 GB cap), P = 96 costs **1.51×** per coefficient block (20 probes: 73.4 s against
    48.5 s, and 72.4 s against 47.1 s) and **2.55×** per data module.
  - Folding keeps the 224-bit slots.
- **Choice: folding (D5).** Receipts are in `docs/campaign/studies/HD-RUNG2/m0c/`.

## Design decisions (for the audit)

**D1. Real points only.**
- The consumer needs only real points. Its per-cell premise is `hcell` (`HD11964/Glue.lean`,
  `bracket_bound_of_cellBounds`, `range_bound_of_cellBounds`): `‖G (θ : ℝ²) (cellMapC c Mx (u : ℝ⁶))‖ ≤ η` for
  `|u_j| ≤ 1`.
- With forward mode there is no Cauchy step in the cell variables, and the angle derivatives act exactly on Fourier
  series. So the new models claim nothing at complex points.
- Consequences:
  - no holomorphy on complex polydiscs or strips is needed;
  - kamx-hd11964's complex-polydisc conditions (HD11964-HOLO: Kepler slack ≤ 0.011, or failing) and the
    commutation lemmas (2b)–(2e) are off the critical path, except one generic lemma (K5 below);
  - derivatives are real line derivatives at real points (`dUR`, `dLR`), which visit only real points. So a function
    that agrees with the real chart function at real points has the chart's real derivatives, and no extension
    argument is needed.

**D2. A model is a pinned polynomial plus a Fourier majorant of its remainder.**
- **The polynomial part** is the exact packed Taylor × Fourier polynomial `pinPoly x` (pins: no node radii).
- **The remainder** `f − pinPoly x` is, at every real cell point, an absolutely convergent Fourier series in `θ`:
  - per mode on the window, its coefficients are bounded uniformly in `v` (`ρ k`);
  - the rest is an `ℓ¹` part with `(1 + |k|₁)^q`-weighted sum at most `σ`, which absorbs the off-window tail
    (v3).
- Every error lands in `ρ` per mode: rounding to the pins, the window → box reduce, the degree truncation.
- The weighted `ℓ¹` is a Banach algebra (`wt(k + l) ≤ wt(k) wt(l)`). So products, and the Kepler fixed point in the
  majorant cone, produce the representation and its tail themselves (the Wiener algebra). No strip decay is used.

**D3. Forward mode: derivatives are modelled as functions in their own right.**
- A slow derivative `dUR j f` gets its own pinned majorant model, built through the calculus identities at real
  points:
  - product rule;
  - quotient and square-root rules;
  - implicit differentiation of the Kepler fixed point;
  - the differentiated homological equation.
- Each identity needs only real differentiability at real points. For the base functions this is a named premise
  supplied by kamx-hd11964 (K1).
- The angle derivatives are exact: `|k_i| ρ_k` on the majorant (the closed-form ramp on the majorant array), and
  the weight order drops by one on the tail.

**D4. No slow levels.**
- Without Cauchy, the `R₀ = 64/49` enlargement and the `s = 7/8` rescales serve no purpose. The models live on the
  cell itself (`|u_j| ≤ 1`), and the slow derivative of a polynomial is the exact shift (`dShiftOk`, factor
  `m_j + 1`).
- To be confirmed by the real forward-mode mirror (M0b).

**D5. The rounding fix: fold the chart scales into the derivative models.**
- Forward mode makes folding natural: a leaf's derivative is computed directly in chart coordinates (`∂/∂x_j =
  h_j⁻¹ ∂/∂u_j`; the rotated `(ξ_b, η_b)` pair through `R(a, b) diag(h₄⁻¹, h₅⁻¹)`).
- Every later derivative model inherits those coordinates, so no bracket carries a constant larger than `2⁻¹`, and
  the absolute `2^-P` rounding is no longer multiplied by up to 3·10⁴.
- P = 96 is measured against it as the owner asked (M0c).

**D6. Inverse and square root per mode.**
- `1/x` is `y Σ_n E^n`, with `E = 1 − x y` from the pinned candidate `y`. The per-mode majorant is the first `N`
  Neumann terms as explicit convolutions, plus the weighted-`ℓ¹` tail `‖y‖ ‖E‖^{N+1} / (1 − ‖E‖)` into `τ`.
- **Erratum in my float mirror:** `|y| ∗ |E| / (1 − ‖E‖)` per mode is not a valid per-mode bound, because
  convolution powers spread. Numerically it is minor, since `‖E‖ ≈ 0.003–0.02`. The square root is handled likewise.

**D7. The Kepler leaves.**
- The real fixed point `φ = T(φ; θ, v)` is solved in the majorant cone. This gives a majorant model of the true
  solution, with its uniqueness at real points.
- The leaves' slow derivatives come by implicit differentiation, `∂φ = ∂_v T / (1 − ∂_φ T)` (an inverse witness),
  with no second fixed point.
- Second derivatives are obtained the same way, from the differentiated identity.

**D8. The `F − G` form.**
- `G_i − Λ_i` is built in the layer from the chart leaves at `ν' = ν/√(1 + μν)`: products, `inv`, `sqrt`; no slow
  derivatives are needed.
- The answers to kamx-hd11964's PROD-G questions:
  - no pinned `F − G` coefficients are needed;
  - degree 3 suffices;
  - its `GmL_coef` serves as a cross-check of the candidates.

## Statements (v4; the Lean is `docs/campaign/studies/HD-RUNG2/Rung2Draft.lean.txt`, type-checked)

### S1. Real points and Fourier majorants

- **Real points.** `rθ t`, `ru v`, `realCell d = {|v_j| ≤ 1}`. The weight is `modeWt q k = (1 + |k|₁)^q`, i.e.
  `polyWt` in `PackedTF.Wiener` (built).
- **`FMaj n d q win ρ σ R`.** At every real cell point `v`, `R(·, v) = Σ_k (a_k(v) + b_k(v)) e(k·θ)` at real `θ`:
  - the **per-mode part** `a` is supported on `win`, with `‖a_k(v)‖ ≤ ρ k`;
  - the **`ℓ¹` part** `b` has `Σ_k (1 + |k|₁)^q ‖b_k(v)‖ ≤ σ`, carries no mode information, and absorbs every
    off-window tail;
  - nothing is ever spread per mode.
  `character k θ = exp(2πi k·θ)`, which is kamx-hd11964's `charE` for `n = 2`.
- **`WinArr win ρ`.** `ρ ≥ 0`, and `ρ = 0` off `win` (AUDIT v3 R3). Level 2's `majOf` satisfies it by
  construction.

### S2. Pinned majorant models

- **`TFPinM jb M mons x q win ρ σ f`** is `FMaj` of `f − pinPoly x`. The pinned polynomial is exact: no node radii.
  Every rounding, reduce and truncation error goes to `ρ` per mode.
- **The arrays.**
  - `coefR F k = torusCoeff (F ∘ rθ) k`;
  - `pinFun jb x i` is the `i`-th coefficient function;
  - `absAll` (`Σ_i |x̂_i(k)|`) and `absDeg` (by degree class);
  - `mconv`, `cconv`: convolutions over the support of the first argument;
  - `wl1`;
  - `PinSupp`: the pins vanish off the box `Bx`, implied by `SRep`'s box condition.
- **Level 2.** A packed majorant array is nonnegative slot data `dm` on the window layout at scale `2^P`; its
  read-back is `majOf`. Each kernel check implies its level-1 spec.

### S3. Block specs (level 1, concrete `Prop`s; a level-2 kernel check implies each)

| block | spec in the draft | status |
|---|---|---|
| product | `MulSpec` / `mulPerMode` / `mul_stmt`. Tables (`partOk`, `pgOk`, the truncated list `tl`); supports `PinSupp`; `WinArr` of `ρA`, `ρB`, `ρC` (C-A); `Big ⊇ Bx ∪ win` and all pairwise sums (C-B); `win_le` (per-mode); `tail_le` (`σC` ≥ the off-window `mulPerMode` mass plus the five weighted cross terms). | true per AUDIT v3 (with C-A, C-B) |
| angle derivative | `dLR_stmt`: the per-coefficient `tfDThOk`, `|k_i| ρ ≤ ρ'`, weight `q + 1 → q`, `σ` kept | true per AUDIT v3 |
| masks | `mask_stmt`: `0 ∉ S ⊆ win`; `(1 − Π_S)` keeps mode 0 (C3); both halves keep `σ` (C-D) | true after C-D |
| inverse | `inv_stmt`: `N` Neumann majorants with `ν_{m+1} = ν₁ ∗ ν_m` (C-C) and their supports inside `Big`; `σY ≥ the off-window mass + ‖Y‖_w (σE/(1 − e_w)² + e_w^{N+1}/(1 − e_w))`, `e_w < 1` | true after C-C (per AUDIT v3) |
| bound | `‖f‖ ≤ Σ_{i,k} ‖x̂_i(k)‖ + Σ_win ρ + σ` at real points (N2) | to be written as a `Prop` with M1 |
| sum, scale, affine | `ρC ≥ ρA + ρB + pinErr`, `σC ≥ σA + σB`; `|c|` scalings | to be written with M1 |
| `sqrt`, `exp` | the residual witness, as `inv` (binomial / exponential series: `N` explicit terms per mode, the rest in `σ`) | to be written before M2 |

### S4. Forward mode at real points

- `dUR`, `dLR` are real line derivatives: only real points are visited.
- **`RegC3 F`** is the regularity premise (R3): `C³` jointly on an open set of real points containing torus ×
  closed cell.
- **Calculus statements.** Product, quotient, square root, the chain rule through the cell map, and Schwarz
  symmetry `dUR ∘ dLR = dLR ∘ dUR`, each under `RegC3` (`dUR_mul_stmt`).
- **The model theorems are compositions.** A model of `∂(f g)` is `mul + add` of the models of `f, ∂f, g, ∂g`. The
  same holds for `1/g` (`−Y² ∂g`), `√g` (`Y ∂g / 2`), and second order (M0b's ledger, R2).
- **K5** (`dUR_torusCoeff_stmt`): `∂_v` commutes with `torusCoeff` under `RegC3`. It is this worker's.

### S5. Kepler leaves (rewritten for C2; R1, R2 of AUDIT v3)

- **The unknown.** For each planet it is the periodic correction `φ = F − λ`, solving `Φ(φ) := φ − T(φ) = 0` with
  `T(φ) = v₀ sin(λ + φ) − v₁ cos(λ + φ)` (`tf_cell.chart_jets`; kamx-hd11964's chart through K1).
- **Newton–Kantorovich in the real subalgebra** (R2). We work in functions real at real points: the candidate `x`,
  the inverse witness `J` and the data are real there. The fixed point is then real.
- **The data.**
  - the residual `Φ(x)`, modelled through the `exp` block (`sin`, `cos` of a model);
  - `J ≈ (1 − ∂_φ T(x))⁻¹`, by `inv_stmt`;
  - `Y₀ ≥ ‖J Φ(x)‖_w`, `Z₀ ≥ ‖1 − J (1 − ∂_φ T(x))‖_w`;
  - `C` bounding `‖∂²_φ T‖_w` on the ball `B(x, r)`, through the `exp` block (`cosh` of the ball radius).
- **The conditions.**
  - `Y₀ + Z₀ r + ‖J‖_w C r²/2 ≤ r` (the self-map);
  - **and** `Z₀ + ‖J‖_w C r < 1` (the contraction, R1).
- **The conclusion.**
  - A unique real fixed point in `B(x, r)`.
  - At every real point it is the chart's `φ*`. The real Kepler equation has exactly one real solution, since
    `|∂_φ T| ≤ e < 1` at real `φ`.
  - The per-mode majorant is `|J Φ(x)|` plus the uniform terms in `σ`.
- **Derivatives (D7).** `∂_v φ* = (∂_v T)/(1 − ∂_φ T)`, from the same `J` (`inv_stmt`), under `RegC3` (K1).
- **Statement.** It is to be written as a `Prop` before M2 and audited with M2.

### S6. The homological solution (draft, type-checked)

```lean
def homSol (S : Finset (Fin n → ℤ)) (om : (Fin d → ℝ) → Fin n → ℝ)
    (P : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) (t : Fin n → ℝ) (v : Fin d → ℝ) : ℂ :=
  ∑ k ∈ S, torusCoeff (fun s => P (rθ s) (ru v)) k *
    (Complex.I * ∑ i, ((k i : ℤ) : ℂ) * (om v i : ℂ))⁻¹ * character k (rθ t)
```

- **Witness theorem.** Take a candidate `χc` with residual `E = Π_S P − (ω·∂_λ) χc`, with `ω` a θ-constant model.
  If `|k·ω(v)| ≥ δ_k > 0` on `S` and the window, then `TFPinM xχ (ρE/δ, …) (homSol S ω P)`.
- **Derivative.** `dUR j (homSol S ω P)` is `homSol S ω (dUR j P) − Σ_{k∈S} P̂_k (i k·∂_jω)/(i k·ω)² e_k`. It needs
  `dUR j` to commute with `torusCoeff` (K5). It is modelled by the same witness with the differentiated residual.

### S7. The per-cell theorem (consumer form; the target of the rehearsal)

Notation, for a cell with centre `c`, matrix `Mx = cellMap`, half-widths `h` and frame `(a, b)`:
- the chart coordinates `x = cellMapC c Mx u` and the angles `λ = 2πθ`;
- `pbX a b`, the Poisson bracket in chart coordinates `(λ, Λ, ξ, η)` at real points, through `dLR`, `dUR` and the
  cell map. Its sign convention is that of `KAM.Application.LambdaDrift.pb` (kamx-hd11964's `pb a b =
  fderiv a (X_b)`);
- `Π_S F = Σ_{k∈S} F̂_k e_k`;
- `r₁ = (1 − Π_S) P`, `χ₁ = homSol S ω P`, `A₂ = (P + r₁)/2`, `G₂ = pbX A₂ χ₁`, `χ₂ = homSol S ω G₂`,
  `r₂ = (1 − Π_S) G₂`;
- `rate₂ᵢ = −D_i r₁ − D_i r₂ + pbX (D_i r₁) χ₁ + pbX (D_i χ₂) P − ½ pbX (pbX (D_i χ₁) χ₁) P`.

**The theorem** (per planet `i`; `P` the true perturbation in chart coordinates, from the leaves):

```text
∀ t : Fin 2 → ℝ, ∀ v ∈ realCell 6,
  ‖rate₂ᵢ (rθ t) (cellMapC c Mx (ru v))‖ ≤ ηᵢ
  ∧ ‖(D_i χ₁ + D_i χ₂ − ½ pbX (D_i χ₁) χ₁ − (Gᵢ − Λᵢ)) (rθ t) (cellMapC c Mx (ru v)) − c₀ᵢ‖ ≤ wᵢ
```

The rate conjunct has exactly the form of `hcell` in `bracket_bound_of_cellBounds`. The `F − G` conjunct has the
form of `hcell`, but its glue is new (K7: an `F − G` range glue on `ReducedRange`), because
`range_bound_of_cellBounds` links `F − Λ_i`, not `F − G_i` (C4). The
`(1 − Π_S)` forms of `r₁`, `r₂` are equal to kamx-hd11964's `residual₁`, `residual₂` by their tail lemmas
(`residual₁_tail`); that equality is part of the link K4.

## Interface with kamx-hd11964 (requests, through the orchestrator)

| | what | who | used by |
|---|---|---|---|
| **K1** | **The leaves at real points.** The Kepler equation `φ = T(φ; θ, v)` of each planet in the cell variables, `T` in the form of S5 (from LP's chart / `planetChartC` at real points). The chart's `q`, `p` as explicit formulas in `(θ, v, φ)`. `φ` C³ in `v` along real lines at real points of the cell (forward mode to second order). | kamx-hd11964 | S5; the leaves |
| **K2** | `P = μ fMov(q, p)` at real points of the cell (`lpChart_hamiltonian`), and `G − Λ` at `ν'` as formulas of the leaves (`keplerAction ν'`). | kamx-hd11964 | the pair function, `G` |
| **K3** | `genChi S om P` equals `homSol S ω P` at real points (`fourierCoeff2 = torusCoeff`), with `S = −S`, `0 ∉ S`, `k·ω ≠ 0` on `S` as hypotheses. | kamx-hd11964 (a short link) | S6 |
| **K4** | The links `hlink`: `fderiv F (X_H) = Re rate₂ᵢ` and `F − Λ_i − (G_i − Λ_i) = Re(…)` at the representatives. These come from the P2B identity, `residual₁/₂` as `(1 − Π_S)` forms, `pb` in chart coordinates, and the cell map's chain rule. | kamx-hd11964 | S7 → `Glue` |
| **K5** | `∂_v torusCoeff(F(·, v)) = torusCoeff(∂_v F(·, v))` for `F` C¹ on torus × interval (differentiation under the torus integral). It is generic and on the core side. | **kamx-hd-layer**, unless kamx-hd11964 prefers it (it is their open (2b)) | S6 |
| **K6** | Not needed under D1: complex-polydisc holomorphy, strip-decay tails, (2c)–(2e). The majorant algebra and the Kepler cone produce the tails. | — | — |
| **K7** | An `F − G` range glue (`hlink`: `F − reducedAction i = Re …`, on `HD11964/ReducedRange.lean`) and its bridge (C4). | kamx-hd11964 | S7's second conjunct |
| **K8** | `CoversReps` for the cover with #47 replaced by its four sub-cells (`slab45/subplan45.json`, plan cells `s20`–`s23`). | kamx-hd11964 | the halved cell |
| **K-reg** | (R3) K1 and K2 deliver `RegC3`: `C³` jointly on an open set of real points containing torus × closed cell (e.g. from `keplerSol_analyticAt`), with agreement with the chart on an open set. | kamx-hd11964 | forward mode |
| **K-lib** | (R7) Where the rehearsal's per-cell production library lives: an opt-in library in `applications/hd11964`, importing core `PackedTF` and `HD11964`. | both, through the orchestrator | M4, M5 |

## Milestones (each ends in one independent audit)

| | content | status |
|---|---|---|
| **M0a** | These statements; the type-checked draft | **audited (approve with changes); v2 drafted** |
| **M0b** | The real forward-mode float mirror: no emulation; derivative models carried from the leaves (jets of degree 5); no levels (D4); the D6 inverse. Its figures replace HD-SLAB45's emulated ones, on #49, #46, #47 and s22. It is also the prototype of the producers. | next |
| **M0c** | The rounding fix measured: folding (D5) against P = 96 on one cell's blocks | **done: folding** (above) |
| **M1** | Lean core: `FMaj`/`TFPinM`, the Wiener-algebra lemmas (Cauchy product, termwise angle derivative, tails), the level-1 block theorems, `Abs` (digit-wise absolute value), the packed majorant checks (level 2) | — |
| **M2** | Forward-mode calculus at real points; the inverse and square-root witnesses; the Kepler cone fixed point with derivatives | — |
| **M3** | The homological witness with its slow derivatives (K5); `homSol` models | — |
| **M4** | The producers (Python, exact) and the production assembly per cell; the per-cell theorem S7 | — |
| **M5** | #47 halved (the plan and the cover data); the 2-cell certified rehearsal (s22 or #46, and #49); `HD-RUNG2 LEAN DONE` | — |

**Estimates** [e]:
- Lean on this side is about 3,000–4,000 lines.
- **The per-cell kernel cost is withdrawn (R2).** Second-order forward mode makes each product of order-2 bundles
  about 97 products. M0b counts the real program.
- At one Lean process at a time, the 2-cell rehearsal may take **weeks** of serial kernel time. That is for the
  owner to weigh once M0b's count is in.

## Resume (state, paths, next steps)

- **Branch `hd-layer`.**
  - The statements are in this file and in `docs/campaign/studies/HD-RUNG2/Rung2Draft.lean.txt` (v3). Type-check
    a scratch copy with `lake env lean` under `systemd-run --user --scope -p MemoryMax=4G`.
  - No Lean module is built yet.
- **Mirrors and producers** (`applications/hd11964/scripts/`):
  - `tf_fwd.py` (M0b, real forward mode, `--deg2=K`, `--debug`);
  - `tf_cell.py --DJ=6 --R0=1` (the charts it needs; #49 takes 3 min);
  - `tf_order2float.py` (the emulated mirror; `--fold`, `--round`, `--scalar-reduce`, `--weighted-rem`,
    `--f-mass`; carries the C3 mode-0 bug).
- **Data.**
  - `~/kam-data/hd11964/hd-rung2/m0b/`: charts `chart6-*.json`, results `fwd-*.json` and `.log`.
  - `~/kam-data/hd11964/hd-rung2/m0c/`: the P = 96 tree `prod-c28-p96/`, its logs.
  - Every run is under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`, with `OMP_NUM_THREADS=1`
    and `XDG_RUNTIME_DIR=/run/user/1004 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus`.
- **Plans.**
  - The sub-cell plan for #47 halved: `docs/campaign/studies/HD-LAYER-PIECES/slab45/subplan45.json`
    (`s20`–`s23`).
  - The plan cells come from a read-only copy of `hd11964-p2` at `d68b4609e`
    (`applications/hd11964/validation/cover2-plan-k0.2-d2e-3.json`).
- **M1, built so far** (`KAM/CertificateSharp/PackedTF/`; standard axioms; lines ≤ 100):
  - `Wiener`: `IsWeight`, `polyWt`, the weighted convolution estimates, `fourierSum_mul_real`;
  - `WienerDeriv`: `hasDerivAt_fourierSum_line`, the termwise angle derivative;
  - `Major`: `rθ`, `ru`, `realCell`, `WinArr`, `FMaj` (v4) with `congr`, `mono`, `add`, `smul`, `bound`;
  - `MajorMul`: `mconv`, `wl1`, `FMaj.mul`, the product of remainders;
  - `TrigPoly`: `IsTrig`, orthogonality, `isTrig_pcFun`;
  - `MajorPin`: `FMaj.ofTrig`, `pinFun`, `pinCoef`, `absAll`, `PinSupp`, `isTrig_pinFun`, `FMaj.ofPin`.
  Next in M1:
  - `TFPinM` and `TFPinM.mul` from `MulSpec`, with the `tfPoly` table split restated from `TFRep.mul`'s proof;
  - masks;
  - `TFPinM.dLR`;
  - `.bound`;
  - then level 2 (packed absolute values, majorant convolutions, the dominance check).
- **Next.**
  1. M0b on #46, #47 and s22 (running), then `--deg2=1` at full size on #49 and the rehearsal cell. Choose the
     rehearsal cell (s22 or #46) and `deg2`.
  2. A focused re-audit of v3 (`FMaj` with `σ`, `MulSpec`, `inv_stmt`).
  3. M1, the Lean core (`Major.lean` and friends). Reuse `KAM.Strip.FourierBasic`/`FourierSeries`/
     `FourierDerivative` (`torusAverage_character`, `hasSum_torusCoeff_mul_character`,
     `summable_coeff_mul_character`, `torusCoeff_finset_sum_mul`, `torusCoeff_fderiv_real`).
- **Waiting on kamx-hd11964, through the orchestrator:** K1–K5, K7, K8, K-reg, K-lib.
