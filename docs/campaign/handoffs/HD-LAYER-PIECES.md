# Handoff HD-LAYER-PIECES (HD 11964 phase 2: the engine pieces and a 2-cell rehearsal)

Worker kamx-hd-layer, branch `hd-layer`, 2 November 2026. Owner decision (Scott, about 08:40 UTC): **build pieces only**.
That means the remaining kernel pieces and a 2-cell rehearsal (the worst cell and one interior cell of the 50-cell
fitted cover), with no full run.

This worker's part is the engine:
- the closed-form masked ramp;
- the order-2 identity program as kernel blocks;
- the Kepler-part leaves check;
- the rotated cell map;
- the single production theorem over all probes of one cell.

kamx-hd11964 does the Lean lemmas: the Cauchy bounds, the certified χ* remainder, and the link to the chart function.
P = 64 as ruled. One Lean process at a time under 4 GB, with the 20 GB anon gate.

Nothing was pushed. All Lean is additive (new modules only, roots regenerated). No existing `.lean` file was edited.

**Status.** The engine pieces are built.
- Every piece builds and uses only the standard axioms. `scripts/lint_sources.sh` passes every source check; only its
  ABI step fails, for an environmental reason (frozen oleans missing in the worktree, as before).
- **The 2-cell rehearsal ran:**
  - the order-2 program in the bit-exact mirror on both cells;
  - the single production theorem of the pair function at full size, on both cells: #28 in 2710 CPU-s, #49 in
    4070 CPU-s; the assemblies take 9–10 s;
  - the new block kinds at full size.
- **Main finding: the five-term bounds are not usable as designed.**
  - They are dominated by the remainders that the Cauchy factors put on derivatives.
  - The polynomial parts have the expected order-2 size (`T₄ ≈ 8·10⁻¹¹`, `T₅ ≈ 5·10⁻¹⁰` on #28; `T₁ ≈ 2·10⁻¹⁰` on #49).
  - But `a₅ ≈ 10⁻²` to `6·10⁻²` with the producer's input remainders, and `≈ 2·10⁻⁸` even with exact inputs
    (#49), where the polynomial `T₅ ≈ 3·10⁻⁹`.
  - See "The rehearsal" and "Design findings". This is the owner's and orchestrator's decision point, not a bug in
    the blocks.

## What was asked and what is built

| item (orchestrator, 2 Nov) | status | where |
|---|---|---|
| the closed-form masked ramp | **built and measured.** General proof. On the worst box (363 × 43, stride 85, 224 bits): rows +0.48 s and columns +0.11 s of kernel time, +125 MB, an attack decided `false`. The list walk was OOM-killed at 4 GiB there. | `RampM.lean`, `rampm_probe.py` |
| the order-2 identity program as kernel blocks | **built, both sides.** Lean: the angle derivative `tfDThOk` (ramp × i, pinned), the slow derivative (shift table `dShiftOk`, exact dyadic factors `dShiftZOk`), rescale, tail `tfTailOk`, pins, `TFModelS` products, sums and scales on narrower strips. Mirror: `tf_order2.py` runs the whole program (`T1`–`T5`, `F − Λ`, both planets) as these blocks. Full-size probes of the two new kinds pass. **Not generated:** the program's Lean assembly theorem (the per-conjunct theorems over the 25k blocks); the pair-function production below is that pattern, built. | `Deriv`, `ModelS`, `Mask`, `tf_order2.py`, `order2_probe.py` |
| the Kepler-part leaves check | **partial.** The analytic pieces are in Lean: `TFModelS.cexp_of_partial` (exp of a model from its truncated series), `sin_eq_exp`/`cos_eq_exp`, with `Kepler.lean`'s `TFRep.fixedPoint` and `kepler_lipschitz`. The leaves' kernel program (producer and probes) is **not built**; see "Kepler leaves: the program". | `KeplerExp.lean` |
| the rotated (non-diagonal) cell map | **done in the producers and the Lean bound.** `tf_cell.py --plan --cell --R0` reads the exact rational plan cell (centre, half-widths, frame) and expands planet b's pair through `R(a, b) diag(h₄, h₅)`. The generators come from `prod2_hp.py --plan`. The bracket's `(ξ_b, η_b)` term is scaled by `1/(h₄ h₅)` (determinant 1). Cell #28 is a rotated wedge (60°). Lean: `cellMap`, `TFModel.bound_of_cellMap` (earlier); kamx-hd11964's `AffineCell.map_eq_cellMap`. | `tf_cell.py`, `tf_order2.py` |
| the single production theorem over all probes of one cell | **built at full size for both cells** (the pair-function program): #28 in 361 modules, #49 in 407, every conjunct its own theorem at named constants (K3), the assembly `cellOk` by `pairPinOk_of` (K2) and `cell_bound` by `pairPinOk_sound`; standard axioms. It needed the **pinned** cell check `pairPinOk` (K1): `pairCellOk`'s `jCand` candidates recompute 2M packed norms per remainder block (measured 186–204 s per block on a 13 × 49 test box). | `PairPin.lean`, `Production.lean`, `production.py`, `build_prod.sh` |

## The rehearsal (P = 64, s = 7/8, R₀ = 64/49, strips 1/1000, 3/4000, 1/2000, 1/4000)

**The cells** (`validation/cover2-plan-k0.2-d2e-3.json`, kamx-hd11964's plan order):
- **#49**: slab 6, the top disc. The worst cell of the cover; frame = identity; `ξ_c ≈ 0.164`; grid 544 × 64.
  - Box `K = (181, 21)`, i.e. 363 × 43, window 725 × 85, 224-bit slots.
- **#28**: slab 2, the 60° wedge, an interior rotated cell; `ξ_c ≈ 0.092`; grid 256 × 80.
  - Box `K = (85, 26)`, i.e. 171 × 53, 224-bit slots.
- Mode set `S`: `|k_c| ≤ 80`, `|k_b| ≤ 20` (the generators').

**Inputs**, all in the base variable `v₀ = u/R₀` (the polydisc `D(1)` is `R₀ ×` the fitted cell):

| input | how | #28 | #49 |
|---|---|---|---|
| chart data | `tf_cell.py --plan --cell=K --R0=64/49` | 30 s | 15 s |
| pair function `f` | the slice (`tf_slice.slice_run`); its remainder is the producer's Taylor estimate | `r_f = 1.46·10⁻²`; 655 s | `r_f = 4.3·10⁻³`; 777 s |
| `P = μ f` | `μ` rounded to `2^-64`, the rounding into `r_P` | `r_P = 7.6·10⁻⁶` | `r_P = 2.3·10⁻⁶` |
| `χ₁`, `χ₂` | kamx-hd11964's `prod2_hp.py --plan --cell=K` (read-only copy of `hd11964-p2`), rescaled by `R₀^{|m|}`, degree ≤ 3. Remainder estimates: `χ₁` 2 × its degree-4 ℓ¹ norm; `χ₂` the degree-3/degree-2 ratio | `r_χ₁ = 2.6·10⁻⁷`, `r_χ₂ = 1.1·10⁻¹⁰`; generators 3:13, 5.0 GB | `r_χ₁ = 6.3·10⁻⁸`, `r_χ₂ = 2.9·10⁻¹¹`; generators 4:56, 7.2 GB |
| the order-2 program | `tf_order2.py` (mirror, single-threaded) | 1:25 h, 3.4 GB | 1:17 h, 3.8 GB |

**Figures.** Sup bounds on the real cell, both planets. "exact inputs" means `r_P = r_χ = 0`, with the blocks' own
rounding and truncation radii kept (`--zero-rem`).

| cell | inputs | planet | `a₁` | `a₂` | `a₃` | `a₄` | `a₅` | `η` | `sup |F − Λ|` | tail of rem. (T1 / T2) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| #28 | producer | c | 0 | 0 | 0 | 5.8e-6 | 6.2e-2 | 3.1e-2 | 5.2e-4 | 32 / 70 |
| #28 | producer | b | 0 | 0 | 0 | 5.8e-6 | 6.2e-2 | 3.1e-2 | 7.2e-4 | 32 / 70 |
| #28 | exact | c | 0 | 0 | 0 | 8.0e-11 | 7.5e-9 | 3.8e-9 | 2.2e-5 | 1.5e-8 / 1.3e-2 |
| #28 | exact | b | 0 | 0 | 0 | 8.6e-11 | 3.1e-8 | 1.6e-8 | 2.2e-4 | 1.5e-8 / 1.3e-2 |
| #49 | producer | c | 2.1e-10 | 3.6e-12 | 5.5e-11 | 1.4e-6 | 9.7e-3 | 4.9e-3 | 1.3e-4 | 9.5 / 18 |
| #49 | producer | b | 1.9e-12 | 6.2e-14 | 1.2e-11 | 1.4e-6 | 9.7e-3 | 4.9e-3 | 1.8e-4 | 9.5 / 18 |
| #49 | exact | c | 2.1e-10 | 3.6e-12 | 2.6e-11 | 4.8e-10 | 2.0e-8 | 1.1e-8 | 3.2e-5 | 1.4e-8 / 1.1e-2 |
| #49 | exact | b | 1.9e-12 | 6.2e-14 | 1.2e-11 | 1.5e-10 | 1.8e-8 | 9.3e-9 | 8.5e-5 | 1.4e-8 / 1.1e-2 |

How to read the table:
- `a₁ = a₂ = a₃ = 0` on #28: the explicit tails `(1 − Π_S)` of the polynomial parts are below `2^-64`. The modes
  beyond `S` decay as `e^{−0.8 |k_c|}` at `e_c ≈ 0.34`.
- On #49 (`e_c ≈ 0.66`) they are not: `a₁ = 2.1e-10` for planet c. This is the size of kamx-hd11964's high-precision
  `T1`, which is `2.2e-10` on the slice cell.
- The tail of the remainder is the crude `(1 + |S|) r / (2π Δρ)` (open item, below).
- Of `a₅` with exact inputs, the remainder part is 6.9e-9 (c) and 3.1e-8 (b). These are the products' degree-3
  truncation radii carried through two slow levels and three strips.
- Of `a₅` with exact inputs on #49, the remainder part is 1.7e-8 (c) and 1.75e-8 (b).
- The polynomial parts:
  - on #28: `T₄ ≈ 7.6e-11` (c) and `8.0e-11` (b); `T₅ ≈ 5e-10` (c and b); `|F − Λ| ≈ 2.2e-5` (c) and `2.2e-4`
    (b);
  - on #49: `T₄ ≈ 4.6e-10` (c) and `1.4e-10` (b); `T₅ ≈ 3.3e-9` (c) and `0.7e-9` (b); `|F − Λ| ≈ 3.2e-5` (c) and
    `8.5e-5` (b).
- These agree in size with kamx-hd11964's float figures for the fitted cells (`η_c ≈ 1.6e-9` on #46, b's `F − Λ`
  range `≈ 1.6e-4`).
- So the blocks compute the right quantities. The bounds are set by the remainders.

**The kernel, measured.**

| what | where | figures |
|---|---|---|
| production of the pair-function cell | #28, all 361 modules | **2710 CPU-s (45 min)**, wall 2481 s; peak ≤ 4 GiB; 0 kills, 0 failures |
| per module kind | #28 | data modules (21) ≤ 35 s and ≤ 1.9 GB each; coefficient probes (288): 1.50 s + 0.75 s/conjunct + 0.21 s/pair (fit); linear probes (42 × 18 conjuncts): 0.89 s/conjunct, ≤ 4.0 GB; remainder blocks 6–8 s each (pinned); **the assembly 8.8 s, 1.2 GB** |
| `tfDThOk` (ramp × i, pinned output) | #28 box, heaviest instance (`∂_{λ_c}` of the pinned `P`) | 1.01 s kernel, 0.57 GB |
| `tfTailOk` | #28 box | 0.62 s kernel, 0.48 GB |
| attacks | both kinds | the one-ulp attacks are decided `false` |
| closed-form ramp | #49's box | 0.48 s (rows), 0.11 s (columns) above the 0.77 s literal load |
| production of the pair-function cell | #49, all 407 modules (linear groups of 10) | **4070 CPU-s (68 min)**, wall 3782 s; coefficient probes ≤ 1.96 GB, linear ≤ 2.6 GB; 0 kills, 0 failures; **the assembly 10.5 s, 1.1 GB**; standard axioms |
| per module kind | #49 | data (21) ≤ 46 s each; coefficient probes (300): 1.25 s + 2.37 s/conjunct + 0.19 s/pair (fit); linear: 1.41 s/conjunct; remainder blocks 7–10 s |
| `tfDThOk` | #49 box (363 × 43), heaviest (`∂_{λ_c}` of the pinned `P`) | 1.77 s kernel, 0.67 GB |
| `tfTailOk` | #49 box | 1.44 s kernel, 0.57 GB |
| attacks | #49, both kinds | decided `false` |

**The order-2 program per cell (estimated from each cell's own measured unit costs; `prod_costs.py`).**
- Blocks per cell:
  - 6048 coefficient blocks (72 products);
  - 15.9k (#28) and 16.6k (#49) linear blocks (sums, affine, the slow-derivative and rescale scalings);
  - 2016 (#28) and 2540 (#49) ramps;
  - 168 tails and 504 pins.
- Estimates (CPU-h):

  | cell | coefficients | linear | ramps | the rest | order-2 total | + pair function (measured) | per cell |
  |---|---:|---:|---:|---:|---:|---:|---:|
  | #28 | 3.3 | 4.0 | 0.6 | 0.2 | **8.0** | 0.75 | **≈ 8.8** |
  | #49 | 5.8 | 6.5 | 1.3 | 0.4 | **13.9** | 1.13 | **≈ 15** |

- For the 50-cell cover that is ≈ 450–750 CPU-h at P = 64, *estimated*. It excludes the Kepler leaves, and it
  assumes the program as designed. Its accuracy is the open problem below.

## Design findings (for the orchestrator and the owner)

1. **Cauchy factors on remainders swamp the order-2 terms.**
   - Each derivative of a model costs its remainder `1/(1 − s) = 8` (slow) or `1/(2πΔρ) ≈ 637` (angle, `Δρ = 1/4000`).
   - Then `1/(R₀ h_j)` up to ~`10³` per chart direction.
   - The terms are `O(μ²)`-small against `P = O(μ)`: `T₅/|P| ≈ 10⁻⁶`. So the relative remainders must be about
     `10⁻¹²`.
   - Degree 3 on these cells gives `r_f/|f| ≈ 10⁻²` (the producer's estimate on `R₀ ×` the cell). Even the
     products' own truncation radii give `a₅ ≈ 10⁻⁸`.
   - Options, best first:
     - **(a) Differentiate the program, not the remainder.** Carry the derivative models through every block
       (forward mode: product rule; chain rule for `sqrt`, `inv`, `exp`). Each derivative model then has its own
       remainder from its own blocks, with no Cauchy factor. Cost: about 9× the products for the 8 chart
       directions; second derivatives for `T₅`.
     - (b) A higher Taylor degree (`D = 4`: M = 210, about 6× the cost) with smaller cells.
     - (c) A wider strip ladder (`W.rho = 1/100` divides the angle factor by 10, for about +33 bits of slot width,
       which fits the 2^24 cap at #49: 725 × 85 × 257 ≈ 15.8 Mbit).
   - Recommended: (a) for `P` and the brackets, with (c).
2. **The tails `T1`, `T2`.**
   - The polynomial tails are exact, and below `2^-64` on #28.
   - The tail of a remainder bounded only on `T_{1/1000}` has no useful bound (the crude figure is 32 / 70).
   - Needed: the model remainders certified on a strip wide enough for the `|k| > 80` decay, or a mode-resolved
     remainder.
   - This is the same open item as in `HD-LAYER-interface.md` §6.
3. **The `χ*` remainder is not the bottleneck.**
   - `r_χ₁ ≈ 2.6e-7` and `r_χ₂ ≈ 1e-10` on #28 (estimates).
   - The pair function's remainder `r_P ≈ 7.6e-6` and the product truncations are.
4. **Pinning (K1) is necessary for production.**
   - With `jCand` candidates a remainder block recomputes every candidate norm in the kernel: about 3 min on a
     test box, and it would be OOM at full size.
   - `pairPinOk` reads pinned bounds: 6–8 s per block at full size.

## Kepler leaves: the program (designed, not built)

Per planet, the eccentric correction `φ̃` is a pinned candidate. On planet c's sub-box (k_b = 0), the cost would be
small with a one-axis layout.

The residual:
- `φ̃ − v₀ Im(e^{iλ} e^{iφ̃}) + v₁ Re(e^{iλ} e^{iφ̃})`;
- `e^{iλ}`: one character, an exact node;
- `e^{iφ̃}`: the series to `N ≈ 20` terms (`|φ̃| ≤ 0.7`, tail `0.7^20/20! ≈ 3·10⁻²²`) by `TFModelS.mul` and dyadic
  scales, then `cexp_of_partial`;
- `v₀`, `v₁`: θ-constant Taylor models.

Its sup bound and `kepler_lipschitz` feed `TFRep.fixedPoint`. Then the leaves `q`, `p` follow, as in
`tf_cell.chart_jets`: products, `inv` (`1/J`), `sqrt` (`β`), with the existing witnesses.

Estimated about 60 TF products per planet. On the full 2-D layout that is about 1 CPU-h per cell at #28's costs;
less on one-axis layouts.

Not built: the producer `tf_leaves.py`, the probes, and the one-axis layout. Under design finding 1 the leaves must
also carry derivative models.

## Files

| file | lines | content |
|---|---:|---|
| `KAM/CertificateSharp/PackedTF/RampM.lean` | 469 | **The closed-form masked ramp.** `natF` packings, the masks `bitPat`/`colMask`/`rowMask` (nested `periodic`, general proofs), `maskSel_eq`, `rampCol_eq`/`rampRow_eq`, `rampZM`, `SRep_rampM`, `PCRep.rampM`. The key bound comes from the box corners (`rampBoundOk`), not from a list walk. |
| `KAM/CertificateSharp/PackedTF/Deriv.lean` | 372 | **Derivatives of Taylor × Fourier polynomials.** `pcFun` (the read-back function), the line derivatives `dTh`/`dLam`/`dU`, `hasDerivAt_pcFun_ramp` (`∂_λ` of a packed value is `pcI (pcRampM …)`), the block `tfDThOk`, the `u`-shift table `dShiftOk` and `dU_tfPoly` (with the rescale `s`). |
| `KAM/CertificateSharp/PackedTF/ModelS.lean` | 475 | **Models on a strip `ρ ≤ W.rho`.** `TFModelS` with `mul`/`add`/`affz`/`scaleQ`/`scalez`/`bound`/`rescale`/`perturb`; `TFModelS.pin` (radii into the remainder, `TFPin`), `TFPin.model`. The **conditional helpers** `TFPin.dLam_of_rem`, `TFPin.dU_of_rem`, `TFPin.dU_of_remZ` take the remainder's derivative as the named hypothesis `hR`. |
| `KAM/CertificateSharp/PackedTF/Mask.lean` | 241 | **The tails `(1 − Π_S)`.** `subSel`/`subSel_iff` (sub-box selection ↔ row and column ranges), `subMask_eq` (a shifted `boxPat`), `restrictZ`/`SRep_restrict`, the block `tfTailOk`, `pcFun_pcTail`. |
| `KAM/CertificateSharp/PackedTF/PairPin.lean` | 238 | **The pair cell check with pinned candidates (K1).** `PairPin`, `pairPinOk`, `pairPinOk_sound`, `pairPinOk_of`. |
| `KAM/CertificateSharp/PackedTF/Production.lean` | 34 | `forall_lt_zero`, `forall_lt_succ`: per-coefficient theorems into the quantified conjuncts, with no case analysis. |
| `KAM/CertificateSharp/PackedTF/KeplerExp.lean` | 71 | **The packed exponential.** `TFModelS.cexp_of_partial` (exp of a model from the model of its truncated series), `sin_eq_exp`/`cos_eq_exp`. |
| `scripts/packed_tf/rampm_probe.py` | 92 | Kernel probes of the closed-form ramp at a given layout (base, rows, columns). |
| `scripts/packed_tf/production.py`, `build_prod.sh` | 412 | **The production module tree of one cell**: the book; data modules of named node constants; one theorem per conjunct (K3, balanced forms); the assembly `cellOk`/`cell_bound`. Built one module per capped process. |
| `scripts/packed_tf/order2_probe.py` | 116 | Full-size probes of `tfDThOk` and `tfTailOk` from the order-2 producer's heaviest instances, plus one-ulp attacks. |
| `applications/hd11964/scripts/tf_order2.py` | 397 | **The order-2 identity program in the bit-exact mirror**: pins, ramps, slow derivatives (dyadic `s = 7/8`), rescales, tails, brackets, `T1`–`T5`, `F − Λ`, both planets. |
| `applications/hd11964/scripts/tf_cell.py` | 316 | New `--plan`/`--cell`/`--R0`: a fitted-cover cell (exact centre, half-widths, frame), expanded on `R0 ×` the cell. |
| `docs/campaign/handoffs/HD-LAYER-interface.md` | §6 | The derivative interface for kamx-hd11964 (the exact hypotheses to discharge). |

## Checks

- **Targeted builds**, each alone under the cap, all with no error:
  - `lake build KAM.CertificateSharp.PackedTF.RampM`, `.Deriv`, `.ModelS`, `.Mask`, `.Production`, `.PairPin`,
    `.KeplerExp`;
  - the new layer builds in 1–3 s per module.
- **Lines**: no line over 100 characters; the largest new file has 475 lines. Roots regenerated with
  `python3 -I scripts/gen_root_imports.py`.
- **`scripts/lint_sources.sh`**:
  - module system: PASS (4473 files);
  - unit tests: 25 OK;
  - FROZEN-ANCHOR GUARD OK;
  - the ABI step fails, for an environmental reason: `object file …/KAM/Frozen/Magnetic/Defs/MagAlpha.olean …
    does not exist`, the frozen oleans missing in this worktree, as at HD-LAYER.
- **Axioms**: `docs/campaign/studies/HD-LAYER-PIECES/axioms.txt`.
  - `rampCol_eq`, `rampRow_eq`, `SRep_rampM`, `PCRep.rampM`, `hasDerivAt_pcFun_ramp`, `dU_tfPoly`,
    `TFModelS.mul`/`bound`/`rescale`/`pin`, `TFPin.model`, `TFPin.dLam_of_rem`, `TFPin.dU_of_remZ`, `subMask_eq`,
    `SRep_restrict`, `pcFun_pcTail`, `pairPinOk_sound`, `pairPinOk_of`, `TFModelS.cexp_of_partial`, and the
    production theorems `HDProd.C28.cell_bound`, `HDProd.C28.cellOk`, `HDProd.C49.cell_bound` and
    `HDProd.C49.cellOk`: `[propext, Classical.choice, Quot.sound]`.
  - `forall_lt_succ`: no axioms.
- **No forbidden constructs**: no `sorry`, `axiom`, `native_decide`, heartbeat or recursion-depth override.
  - The generated production modules hit the heartbeat limit (a nested 6-table list literal) and code-generation
    recursion (7k-element lists).
  - Both were fixed by structure: one definition per table, and `noncomputable section`. No option was raised.
- **Receipts** (`docs/campaign/studies/HD-LAYER-PIECES/`):
  - `production-c28-receipts.csv`: 361 modules;
  - `production-c28-summary.json`, `costs-c28.json`;
  - `order2-c28.json`, `order2z-c28.json`;
  - `block-probes.csv`: the ramp and the order-2 block probes;
  - for cell 49: `production-c49-receipts.csv`, `production-c49-summary.json`, `costs-c49.json`, `order2-c49.json`,
    `order2z-c49.json`.

## Deviations

1. **The memory caps during the afternoon.**
   - At 11:26:58 UTC the systemd user manager of `scott` exited: no login session was left and lingering is off.
     `/run/user/1004` and `user-1004.slice` disappeared.
   - It killed (SIGTERM, exit 143) the cell-28 production build at `P.lin_10` (326 of 361 modules done) and both
     #49 order-2 runs.
   - `systemd-run --user` failed after that ("Failed to connect to bus"). Enabling linger is an administrator setting
     and was not touched by this worker. The orchestrator enabled it about 12:05 UTC, and the cgroup caps are back.
   - From 11:30 every run went through `scripts/packed_tf/capped.sh`:
     - it uses `systemd-run` when the bus answers;
     - otherwise a watchdog sums the anonymous RSS of the command's process tree every 0.2 s and kills the tree
       above the cap (4 GiB Lean, 8 GiB Python);
     - `anon_gate.sh` reads the 20 GB gate from the processes' `RssAnon`.
   - The receipts record the mode (`mode watchdog` or `mode systemd`, `peak_anon_bytes`). One Lean process at a
     time was kept.
   - The jobs already running at 12:05 (both #49 order-2 runs, the #49 production generation) finished under the
     watchdog. Every later launch, including the #49 production build and the probes, ran under `systemd-run`.
   - Under the watchdog the largest Lean peak was `lin_10`'s 3.76 GiB anon. No kill occurred.
2. **kamx-hd11964's generator producer was run** from a read-only `git archive` copy of `hd11964-p2`
   (`prod2_hp.py --plan … --cell=49` and `--cell=28`), into `~/kam-data/hd11964/hd-layer/gen-c*.json.gz`. Their
   files were not modified.
3. **All remainders in the rehearsal are producer figures:**
   - the Taylor estimates of the slice;
   - the `χ` top-degree estimates;
   - the Cauchy factors applied by the mirror;
   - the crude tail bound.
   The kernel checks the blocks. The remainder lemmas are kamx-hd11964's and are not built.
4. **The tolerance of the `χ` box.** `load_gen` drops generator modes outside the layout's box. None are dropped on
   the two cells (`S` ⊂ box); the drop matters only for the small debug configuration.

## Suspected errata

None in the pinned sources.

## Owner and orchestrator questions (recorded; conservative options taken)

1. **The five-term bounds** (design finding 1).
   - Move to forward-mode derivative models ("differentiate the program"), with a wider strip ladder?
   - Or raise the Taylor degree and shrink the cells?
   - Nothing was changed: the blocks serve both. Option (a) re-uses every block built here.
2. **`T1`, `T2`**: whose lemma bounds the tail of a remainder, and on which strip? This affects `W.rho`, and with it
   the slot width.
3. **Lingering for `scott`**: resolved. The orchestrator enabled it at about 12:05 UTC. `capped.sh` keeps the
   watchdog only as a fallback.

## Resume

From the repository root (`~/KAM-dev-worktrees/hd-layer`), all through the cap wrappers:

    O=$HOME/kam-data/hd11964/hd-layer
    P=<plan>   # applications/hd11964/validation/cover2-plan-k0.2-d2e-3.json on hd11964-p2
    python3 -I applications/hd11964/scripts/tf_cell.py $O/chart-c28.json --plan=$P --cell=28 --R0=64/49 \
      --Kc=85 --Kb=26 --Nc=256 --Nb=80          # 30 s
    # generators: kamx-hd11964's prod2_hp.py --plan=$P --cell=28 --out=$O/gen-c28.json.gz (8 GiB, ~5 min)
    scripts/packed_tf/capped.sh 8G i.txt python3 -I applications/hd11964/scripts/tf_order2.py \
      $O/chart-c28.json $O/gen-c28.json.gz $O/order2-c28.json --samples=$O/order2-c28-samples.pkl   # 1.5 h
    scripts/packed_tf/capped.sh 8G i.txt python3 -I scripts/packed_tf/production.py $O/chart-c28.json \
      $O/prod-c28 --name=C28                    # 55 min under load
    scripts/packed_tf/build_prod.sh $O/prod-c28 4G   # 45 CPU-min; skips built modules
    python3 -I scripts/packed_tf/order2_probe.py $O/order2-c28-samples.pkl DIR O2c28   # then run_probe.sh 4G each
    python3 -I scripts/packed_tf/prod_costs.py $O/prod-c28 --order2=$O/order2-c28.json \
      --samples=$O/order2-c28-samples.pkl --o2log=DIR/log/O2c28

For cell 49, use `--Kc=181 --Kb=21 --Nc=544 --Nb=64` and, for the production, `--nodes=10 --pairs=8`.

The data are under `~/kam-data/hd11964/hd-layer/` (chart, generators, order-2 summaries and samples, the
production trees). They are not in git.
