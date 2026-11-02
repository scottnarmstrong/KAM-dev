# HD-LAYER handoff: the packed Taylor × Fourier layer and one measured cell slice (HD 11964, phase 2, part B)

Worker kamx-hd-layer, branch `hd-layer` (worktree `/home/scott/KAM-dev-worktrees/hd-layer`), from `origin/main`
`d29f5b23`. Brief: `/home/scott/kam-tools/briefs/HD11964-P2.md`, part B. Date: 1–2 November 2026. Nothing pushed.
The data-format note for kamx-hd11964 is `docs/campaign/handoffs/HD-LAYER-interface.md`.

## Result

- **The layer is built and proved** (standard axioms only). New core modules under `KAM/CertificateSharp/PackedTF/`:
  - the Taylor × Fourier semantics and algebra: `TFRep`, the truncated jet product with a bitmask-checked pair
    table, sums, scalars, residual witnesses, the per-cell bound;
  - the kernel blocks, each with its soundness lemma, built on the landed packed jet nodes (`JNode`, `jMul`,
    `jRedW`, `jRed`, `jRenorm`, unchanged);
  - whole-model combinators;
  - **the cell check `pairCellOk` with `pairCellOk_sound`** (the per-cell bound `sup |f̃| ≤ η`), plus its
    conjunct-by-conjunct assembly `pairCellOk_of`;
  - the ramp (list walk), the Kepler witness (function level), pinned candidates, a balanced weight table;
  - toy kernel tests of every block.
- **One cell slice was measured end to end in the kernel**, block by block: the pair function `f` of the worst
  order-2 cell (`e_c = 0.6`, box 281 × 41, 352-bit slots, `P = 128`, degree 3 in 6 slow variables).
  - 412 probes: 6 truncated products (1,938 pair products, 504 output coefficients), 674 linear operations, the
    `sqrt` and `inv` witnesses, 6 product remainders, the bound.
  - **All 412 probes pass.** 216 pass in the generated form. 196 that the 4 GiB cap OOM-killed pass in the
    balanced-table form (`Fast.lean`, equal Booleans); 10 of those needed one operation per probe. Each of the 5
    one-ulp attacks decides `false`.
  - **Measured:** 10,039 CPU-s (2.8 CPU-h) over the passing runs, 3,129 s of it kernel time; 4.4 CPU-h including the OOM-killed first attempts. Per dense complex pair product: 1.0 s of kernel time, 2.9 CPU-s all-in. Estimated per order-2 cell (the identity form): 13.5–44 CPU-h, depending on the optimizations.
- **The extrapolation** (*estimated*) is in the section below.
- **Not built:** the order-2 identity terms' own program; the leaves' kernel check (Kepler); the closed-form ramp
  (the list walk OOMs at the worst box, measured); the production assembly. See "What is not done".


## Files

| file | lines | content |
|---|---:|---|
| `KAM/CertificateSharp/PackedTF/Mono.lean` | 440 | Semantics and algebra. `monoVal`, `polyDisc`, `tfPoly`, **`TFRep`** (the model of `f` on `T_ρ × D(1)`), `CoefBd`; `TFRep.add/neg/smul/mono`; the pair table checks `partOk` (one bitmask) and `pgOk`, `partOk_sum`; **`TFRep.mul`** (the truncated jet product); `TFRep.inv`, `TFRep.sqrt` (residual witnesses); **`TFRep.norm_le`** (the bound on `D(s)`). |
| `KAM/CertificateSharp/PackedTF/Block.lean` | 584 | The kernel blocks and their soundness. **`tfCoefOk`** (one output coefficient of a product: the listed pair products summed on the window, one `jRedW`), `tfAddOk`, `tfAffZOk`, `tfScaleZOk` (dyadic constants `jConstZ`), `tfAffOk`/`tfScaleOk` (rational constants via the landed `jConstQ`), **`tfRadOk`** (a product's remainder), `tfInvOk`, `tfSqrtOk`, **`tfBoundOk`**; **`tfMul_sound`**. |
| `KAM/CertificateSharp/PackedTF/Model.lean` | 224 | `TFModel` (nodes plus remainder model `f`) and the combinators `mul`, `add`, `affz`, `shift0`, `scalez`, `cand`, `inv`, `sqrt`, `bound`. |
| `KAM/CertificateSharp/PackedTF/Pair.lean` | 279 | **`pairCellOk`**: the cell check of the measured program, the pair function `f̃ = ½(Px² + Py²) − ν̃/√(dx² + dy²)`. **`pairCellOk_sound`**: given models of the four leaves, `sup ‖f̃‖ ≤ η` on `T_ρ × D(s)`. |
| `KAM/CertificateSharp/PackedTF/Ramp.lean` | 146 | The axis ramp, list-walk form: `pcRamp`, `packBal`, `rampKeyOk`; `SRep_ramp`, `PCRep.ramp`, `slotSum_rampSlots`. |
| `KAM/CertificateSharp/PackedTF/Fast.lean` | 235 | The packed norm on a balanced weight table: `natPackB`, **`rowsPack_eq_mul`** (`rowsPack w s₀ C rs = natPack (w s₀) rs · C`), `weightRevB = weightRev`, `packNormB`, `pnormB`. The B-variants `jRedWB`, `jRedB`, `jRenormB`, `jCandB`, `tfCoefOkB`, `tfAddOkB`, `tfAffZOkB`, `tfScaleZOkB`, each **proved equal** to its twin (`…_eq`). |
| `KAM/CertificateSharp/PackedTF/Assembly.lean` | 184 | Pinned candidates (`candNode`, `candPinOk`, `candPinOk_sound`, `TFModel.candPin`). The assembly lemmas `tfMulOk_of` and **`pairCellOk_of`** (PREVIEW-PACKEDTF-1, K1 and K2). The cell map: `cellMap`, **`TFModel.bound_of_cellMap`**, `TFModel.bound_of_cell` (HD11964-CELLS). |
| `KAM/CertificateSharp/PackedTF/BlockTests.lean` | 487 | Generated toy kernel tests: a positive case and a one-ulp negative case for every block (21 theorems, default build, 2.3 s). |
| `KAM/CertificateSharp/PackedTF/Kepler.lean` | 156 | The Kepler witness at function level: `fixed_point_ball` (Banach on a ball), **`TFRep.fixedPoint`**, `kepler_lipschitz`. |
| `KAM/CertificateSharp/PackedTF/Tests.lean` | 46 | Cheap default kernel tests of the pair tables (`partOk`/`pgOk`; repeated, missing and wrong pairs are refused). |
| `scripts/packed_tf/gen_block_tests.py` | 199 | Generates `BlockTests.lean` from the mirror. |
| `scripts/packed_tf/{summarize,collect_receipts,make_fast,split_probe,merge_probes}.py` | 232 | Receipt summaries; probe transforms (balanced-table form, split per output, merge). |
| `scripts/packed_tf/tfmirror.py` | 284 | The bit-exact mirror of the blocks (on the jet-node mirror of `scripts/packed/jet_gate_gen.py`), GMP products via ctypes, the book, the probe emitter. |
| `scripts/packed_tf/run_probe.sh`, `run_plan.py` | 136 | One capped Lean process at a time, receipts, summaries. |
| `scripts/packed_tf/extrapolate.py`, `ramp_probe.py` | 131 | The cost extrapolation (estimated); the ramp probe. |
| `applications/hd11964/scripts/tf_cell.py` | 263 | The cell's chart at 224-bit precision: Taylor jets on a grid (Kepler by Newton on jets), then an exact integer DFT at scale 2^200. |
| `applications/hd11964/scripts/tf_slice.py` | 641 | The slice driver: the leaves; the products, sums, witnesses (candidates `S`, `Y`: float64 grid jets, then exact Newton steps in the mirror's arithmetic); the bound; grouping into probes; the one-ulp attacks. |
| `KAM/Root/CertificateSharp.lean` | | Regenerated by `gen_root_imports.py` (10 imports added). |
| `docs/campaign/handoffs/HD-LAYER.md`, `HD-LAYER-interface.md` | | This handoff and the χ data format. |
| `docs/campaign/studies/HD-LAYER/` | | The receipts (`README.md`): `costs-full.csv` (one row per probe), `receipts.csv` (every run), `summary-full.{json,txt}`, `plan-summary-*.json`, `extrapolation.json`, `axioms.txt`, `inputs.sha256`. |

No existing `.lean` file was edited. Nothing under `KAM/CertificateSharp/Packed/` (reused unchanged), the LP lane,
the Moon track, `KAM/Frozen/**` or `manifest/**`. The probes are generated, not committed: they hold one 1,024-bit
hexadecimal chunk per line, as the V2-PACKED probes do (`tf_slice.py` regenerates them deterministically).

## The layer (design §7, new layer items 1–3)

**Representation.** A Taylor × Fourier model of `f(θ, u)` is a list of `M` coefficient nodes plus one remainder.
- Each node is an existing packed jet node `JNode` (`PEnc` on the box, scale `2^P`, radius, norm bound). It is
  indexed by a monomial of the normalised slow variables `u`; the cell's polydisc is `D(1)`.
- `TFRep … φ r f` says `‖f − Σ_i φ_i(θ) u^{m_i}‖ ≤ r` on `T_ρ × D(1)`, where node `i` encloses `φ_i`.
- The model is **streamed coefficient by coefficient**. At the worst cell one model is 84 nodes × 2 parts ×
  4.06 Mbit ≈ 0.68 Gbit, and the kernel charges ≥ 0.1 GB per ingested node. No process could hold a whole model,
  so every block holds only the nodes it reads.
- Kronecker packing of the monomial axes stays rejected (design §7).

**The truncated jet product** (`TFRep.mul`, `tfMul_sound`).
- Output coefficient `k` is `Σ_{(i,j) ∈ pg k} φ_i ψ_j`. Each output is one kernel block (`tfCoefOk`): the pair
  products are summed exactly on the window at `2^{2P}` and reduced once to the box (`jRedW`: candidate computed
  in the kernel, `boxOk`, residual norm into the radius).
- The other pairs (total degree `> D`, or a factor known to be zero) form the list `tl`. Their bounds
  `(nb_i + r_i)(nb_j + r_j)`, plus the cross terms of the remainders, are the product's remainder (`tfRadOk`,
  scalars only).
- The table is checked once per product: `partOk` (every pair `i, j < M` exactly once, by one bitmask over the
  `M²` codes) and `pgOk` (each listed pair adds up to its monomial).

**Linear blocks** (`tfAddOk`, `tfAffZOk`, `tfScaleZOk`) recompute the norm bound of the result from its packed
value (`jRenorm`).
- Without this a residual loses every cancellation. On the small test cell, sup `|S² − r₂|` was 47 without the
  recomputation and 0.06 with it.

**Witnesses** (`TFRep.inv`, `TFRep.sqrt`, `tfInvOk`, `tfSqrtOk`).
- A candidate is a `jCand` node per coefficient (radius 0, every coefficient passing `boxOk`), so it is its own
  exact polynomial (`TFModel.cand`).
- The residual models `1 − f y`, `y² − f`, `f − c_A` and `y − c_S` are computed by the blocks above.
- Their sup bounds close the pointwise estimates `inv_sub_le` and `sqrtE_sub_le` (reused from `JetWit.lean`).
  `Re f > 0` comes from `‖f − c_A‖ ≤ c₁ < c_A`.

**The per-cell bound** (`TFRep.norm_le`, `tfBoundOk`): `Σ_k (nb_k + r_k) s^{|m_k|} + r₀ ≤ η` on `T_ρ × D(s)`.

**The cell check.** `TFModel` carries the coefficient functions existentially; its combinators chain the blocks.
`pairCellOk` is the measured program as one Boolean, and `pairCellOk_sound` concludes the per-cell bound from
models of the four leaves.
- The order-2 identity terms (`HD11964-P2B`) are the same kind of program, with ramps for `D_k` and `u`-shifts
  for the slow-variable brackets. That program is not built (below).

**The ramp, list-walk form** (`pcRamp`, `SRep_ramp`, `PCRep.ramp`).
- Balanced unpacking (`unpackSlots`, reused), then slot `i` times `(keyOf L i)_j`, then balanced repacking
  (`packBal = packSum`). The key bound `rampKeyOk` is decided once per layout.
- Proved, but **measured not viable at the worst layout (PREVIEW K4).**
  - On the small test box (33 × 13 = 429 slots), four ramps take 4.8 s of kernel time and 0.8 GB above the
    baseline: ≈ 2.5 ms and ≈ 0.5 MB per slot.
  - On the worst cell's box (281 × 41, 352 bits), `Ramp_dx2_0` is OOM-killed at the 4 GiB cap after 34 s.
  - Extrapolated: ≈ 30 s and ≈ 5 GB per ramp at that box; the window (561 × 81) is 4× more (`RampW_dx2`, below).
- **The production cell needs the closed-form masked ramp:** `Σ_k k_j d_k B^k = lo_j Z + Σ_ℓ 2^ℓ · (Z masked to the
  slots whose key offset has bit ℓ set)`. That is `O(log D_j)` masked ANDs, with the masks in closed form like
  `boxPat`. Designed here, not built: about 250–400 lines (digit-wise `natPack_land` lemmas, as `Box.lean`).

**The balanced weight table** (`Fast.lean`). The landed `packNorm` builds its reversed weight table `weightRev` by
`rowsPack`, one accumulator step per row. At the worst window (561 rows of 81 × 352 bits), the kernel keeps one
growing intermediate per row:
- measured, the window table alone costs +2.0 GB and +1.3 s of kernel time per process (`D_wrev`), the box table
  +0.4 GB and +0.55 s (`D_wrevb`);
- `rowsPack w s₀ C rs = natPack (w s₀) rs · C` (one-line induction), with `natPack` by halving
  (`natPackB = natPack`), builds the same number in `O(n log n)`;
- the B-variant blocks are proved equal to the landed ones, so each soundness lemma carries over;
- measured: a product probe peaks at 1.9 GB instead of 3.9–4.3 GB, kernel time unchanged within noise.

Probes the 4 GiB cap OOM-killed in the generated form were re-run in the balanced-table form (same Boolean).

**The Kepler witness, function level** (`fixed_point_ball`, `TFRep.fixedPoint`, `kepler_lipschitz`).
- A candidate `φ̃` with residual `‖T φ̃ − φ̃‖ ≤ ρ` and `T` `κ`-Lipschitz on a `δ`-ball (`κ < 1`, `ρ ≤ (1 − κ) δ`)
  encloses the unique fixed point within `ρ/(1 − κ)`. `κ = (‖v₀‖ + ‖v₁‖) e^B` on the complex domain.
- The kernel computation of the residual model (`sin`/`cos` of a Taylor × Fourier model by the packed exponential)
  and the identification of the fixed point with LP's chart are not built.

## The measured cell slice

**What runs.** The pair function `f = |p_c + p_b|²/2 − ν_c ν_b/|q_c − q_b|` of one order-2 cell. It is the
two-angle core of the chart part, built from `dx = q_cx − q_bx`, `dy`, `Px = p_cx + p_bx` and `Py`:
- the six truncated products `dx², dy², Px², Py², S·S, s·Y`;
- the sums;
- the `sqrt` witness (candidate `S`) and the `inv` witness (candidate `Y`);
- the dyadic scalings (`½`, and `ν̃ = ν_c` rounded to `2^-128`, error `3.7·10⁻⁴⁰` added to the final remainder);
- the bound.

Every block is one probe, `decide +kernel`, one Lean process at a time under a 4 GiB cgroup cap
(`run_probe.sh`).

**The cell** (`tf_cell.py`, design §8, the worst corner):
- centre `Λ = Λ̂ − (ρ + d)` (corner −1−1), `e_c = 0.6`, `ξ_c = 0.151407`, `η_c = ξ_b = η_b = 0`;
- polydisc radii `h = (1.1·10⁻³, 4·10⁻³, 0.03, 0.015, 0.08, 0.08)` for
  `u = (dΛ_c, dΛ_b, dξ_c, dη_c, dξ_b, dη_b)`;
- the chart at 224 bits: Taylor jets on a grid, Kepler by Newton on jets, then an exact integer DFT at `2^200`.

**The packed parameters.**
- Box `|k_c| ≤ 140`, `|k_b| ≤ 20`: 281 × 41 = 11,521 slots. Window 561 × 81 = 45,441 slots.
- Slot width 352 bits. The book needs exactly 352, and `352 × 45,441 = 15.99 Mbit` sits under the kernel's
  `Nat.pow` cap of `2^24` bits (V2-PACKED-B3).
- `P = 128`, `lb = 134`, `q = 20`, `ρ = 1/1000`, `w = 1007/1000`.
- Taylor degree `D = 3` in 6 variables: `M = 84`.

**Producer.** 2,974 s in all. That covers the leaves, the six products, two exact Newton steps for the candidates
`S` and `Y` (from float64 grid jets), and the emission of 412 probes.
- Measured in the mirror, the witness checks pass with margins: `sup |r₂ − c_A| = 8.20 < c₁ = 9.69`,
  `sup |S − c_S| = 1.37 ≤ 2.75`, `sup |S² − r₂| = 0.159`.
- **Result:** a model of `f̃` with `sup ≤ η = 1.526`, remainder `0.394`. The remainder is Taylor-truncation
  dominated: kamx-hd11964's finding that this cell is too wide.

**Receipts of the slice** (`docs/campaign/studies/HD-LAYER/costs-full.csv`). Each probe is counted once, by its passing run: the generated form, or its balanced-table form after an OOM kill.

| kind | probes | pass, generated | pass, balanced | fail | CPU-s | kernel s | peak, generated (GB) | peak, used (GB) | pair products |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| product coefficients (`tfCoefOk`) | 288 | 163 | 125 | 0 | 5942 | 1888 | 4.29 | 4.29 | 1938 |
| linear (`tfAddOk`, `tfAffZOk`, `tfScaleZOk`) | 99 | 28 | 71 | 0 | 3577 | 1103 | 4.29 | 4.29 |  |
| candidate boxes (`boxOk` of `jCand`) | 10 | 10 | 0 | 0 | 359 | 79 | 3.45 | 3.45 |  |
| product remainders (`tfRadOk`, `partOk`, `pgOk`) | 6 | 6 | 0 | 0 | 110 | 44 | 1.70 | 1.70 |  |
| witnesses (`tfSqrtOk`, `tfInvOk`) | 2 | 2 | 0 | 0 | 7 | 1 | 0.53 | 0.53 |  |
| per-cell bound (`tfBoundOk`) | 1 | 1 | 0 | 0 | 4 | 1 | 0.51 | 0.51 |  |
| book and weight | 1 | 1 | 0 | 0 | 3 | 1 | 0.45 | 0.45 |  |
| one-ulp attacks (`= false`) | 5 | 5 | 0 | 0 | 36 | 12 | 3.27 | 3.27 |  |
| **total** | **412** | 216 | 196 | 0 | **10039** (2.79 h) | **3129** (0.87 h) | | | 1938 |

Of the 196 balanced passes, 10 linear probes (`Lin_74`–`Lin_83`, the `ν̃ Y` scalings on candidate nodes) passed only after a second split, one operation per probe (`split_any.py`). The OOM-killed first runs cost another 5946 CPU-s (1.65 h). Including them, the slice as run took 15985 CPU-s (4.44 CPU-h).

**Diagnostics** (`diag_log`):

| probe | content | CPU-s | kernel s | peak GB | result |
|---|---|---:|---:|---:|---|
| `D_book` | imports + book + 5 nodes (baseline) | 7.6 | 0.61 | 0.64 | ok |
| `D_wrevb` | baseline + the box weight table | 12.1 | 1.09 | 1.00 | ok |
| `D_wrev` | baseline + the window weight table | 11.9 | 2.13 | 2.68 | ok |
| `Ramp_small` | list-walk ramp, 4 parts, small box 33 × 13 | 7.3 | 4.83 | 1.43 | ok |
| `Ramp_dx2_0` | list-walk ramp, worst box 281 × 41 | 36.6 | — | 4.29 | OOM-killed at 4 GiB after 34 s |
| `RampW_dx2` | list-walk ramp, worst window 561 × 81 | 0.8 | — | 4.29 | OOM-killed at 4 GiB after 28 s |

**Like for like** (the same probes; mean per probe, passing runs only):

| probes | generated, `P = 128` | balanced, `P = 128` | balanced, `P = 64` | balanced, interior cell (`K_c = 80`) |
|---|---|---|---|---|
| `Coef_dx2_0..9` (real-coefficient products) | 19.3 CPU-s, 6.05 s, 3.56 GB (n = 10) | 16.4 CPU-s, 5.18 s, 1.73 GB (n = 10) | 10.4 CPU-s, 3.36 s, 1.25 GB (n = 10) | 9.8 CPU-s, 2.39 s, 1.12 GB (n = 10) |
| `Coef_SS_58..67` (dense complex products) | 17.8 CPU-s, 6.35 s, 4.16 GB (n = 3) | 19.7 CPU-s, 6.81 s, 2.30 GB (n = 8) | 9.4 CPU-s, 3.21 s, 1.15 GB (n = 10) | 12.3 CPU-s, 3.27 s, 1.41 GB (n = 10) |
| `Lin_0`, `Lin_1` (linear) | 29.7 CPU-s, 7.48 s, 4.04 GB (n = 2) | 31.9 CPU-s, 7.61 s, 2.48 GB (n = 2) | 18.0 CPU-s, 5.37 s, 1.73 GB (n = 2) | 16.9 CPU-s, 4.05 s, 1.53 GB (n = 2) |

**Merged probes** (`merge_probes.py`, balanced table):
- `MergeA` = `Coef_dx2_1..3` (7 outputs, 17 nodes): 30.8 CPU-s, 8.19 s kernel, 2.89 GB, against 47.1 CPU-s and 15.72 s for the three separately.
- `MergeB` = `Coef_dx2_4..9` (16 outputs, 31 nodes) and `MergeC` = `Coef_SS_58..61` (4 dense outputs, 16 candidate nodes): OOM-killed at 4 GiB. Under the cap, about 17 nodes per process is the limit.

## Extrapolation to one order-2 cell and to the cover (*estimated*, from the measured rates)

**Measured unit costs** (worst cell box 281 × 41, `P = 128`, groups of ≤ 8 pair products and ≤ 18 nodes per
process). They come from the receipts above and the like-for-like samples:

| unit | CPU-s | kernel s | note |
|---|---:|---:|---|
| one dense complex pair product, inside a coefficient block | 2.92 | 1.02 | `S·S`; includes `jCand`'s norm recomputation (K1) |
| one real-coefficient pair product | 1.6–2.6 | 0.58–0.83 | `dx²`, `dy²`, `Px²`, `Py²` |
| one linear operation (sum, affine, scaling, with norm recomputation) | 4.7 | 1.2 | `Lin_*` |
| one product remainder block (scalars over `M² = 7,056` pairs, table checks) | 18.4 | 7.3 | `Rad_*` |
| one candidate node ingested with its norm | 2.1 | 0.47 | `Cand_*`; once per candidate with K1's pins |
| per-process fixed cost (imports, book, literals) | ≈ 6.5 | ≈ 3.4 | the fit `CPU ≈ 6.5 + 1.45·pairs` over the product probes |

**Measured factors** (same probes, `make_fast.py` copies):
- the balanced table: CPU ×0.85, kernel ×0.85, memory ×0.5;
- `P = 64`: ×0.47 (CPU and kernel), memory ×0.55;
- the interior cell's box (`K_c = 80`, 161 × 41): CPU ×0.62, kernel ×0.49;
- three probes merged into one: CPU ×0.65, kernel ×0.52 (`MergeA`). Six merged probes (31 nodes) exceed 4 GiB
  (`MergeB`).

**Counts per order-2 cell** (*estimated*):
- the phase-1 census: 98 two-angle products, 10,446 pair products;
- the order-2 identity form of `HD11964-P2B`: the five terms and `F − Λ`, for two planets, are 11 brackets of 8
  products. That is ≈ 88 dense products × 455 pairs ≈ 40,000 pair products, ≈ 7,500 linear operations, ≈ 900
  ramps (charged as linear operations: the closed-form ramp is not built), 88 remainder blocks, 294 candidate pins
  (`χ₁`: 210, `χ₂`: 84).

| per order-2 cell | census count | identity form |
|---|---:|---:|
| as measured (`P = 128`) | 15.3 CPU-h (4.8 kernel-h) | **44 CPU-h (14 kernel-h)** |
| `P = 64` | 7.2 (2.2) | 20.7 (6.8) |
| `P = 64` + merged probes | 4.7 (1.2) | **13.5 (3.5)** |
| … at the interior cell's box (`K_c = 80`) | 2.9 (0.6) | 8.3 (1.7) |

| cover | census count | identity form |
|---|---:|---:|
| 100 cells (HD11964-COVER-D), as measured | 1,530 CPU-h (480 kernel-h) | 4,400 CPU-h (1,440 kernel-h) |
| 100 cells, `P = 64` + merged, boxes from `K_c = 80` to the worst | 290–470 CPU-h | **835–1,350 CPU-h (170–350 kernel-h)** |
| 50–200 cells (design §8), `P = 64` + merged | 230–940 CPU-h | 670–2,700 CPU-h |

- **Against design §7.** Its order-2 estimate is 70–300 kernel-h and 140–1,500 CPU-h for the cover.
  - The census-count estimates fall inside that range.
  - The identity form, optimized, lands at the top of it: 835–1,350 CPU-h for 100 cells.
  - Unoptimized, the identity form is ≈ 3× above it. This is the audit's 2–5× warning, now measured.
- **Wall time.** One Lean process at a time, 1,000 CPU-h is about 42 days of serial wall time. A production run
  needs parallel 4 GiB slots, for example 8 at once for about 5 days.
- **The cover's worst cell** (544 × 64 grid, `e_c ≈ 0.66`) has a box of 363 × 43: 1.35× the measured one. At
  `P = 128` its window exceeds the kernel's `2^24`-bit cap; see owner question 2 (`P = 64`).
- **Order 3** (census: 223 products, 71,834 pairs, `M = 210`): ≈ 7× the census order-2 figures, so ≈ 2,000–10,000
  CPU-h for 100 cells, depending on the optimizations. The identity form at order 3 is not derived.

## PREVIEW-PACKEDTF-1 (kamx-pk-cons, read-only pre-audit of `fad3bdf3`): items acted on

The pre-audit found no unsound radius or remainder handling, no conclusion-shaped hypothesis, and additivity. Its
kernel-cost and provenance items:

| item | action | where |
|---|---|---|
| **K1** candidates recompute `pnorm` in every probe | `candNode` (literal node, radius 0, pinned norm bound) plus `candPinOk` (one block per candidate: `boxOk` both parts, packed norm ≤ the literal), `candPinOk_sound`, `TFModel.candPin` | `Assembly.lean`. Toy test `pin_ok`/`pin_bad`. The measured probes still use `jCand`: their cost includes the repetition, an upper bound. |
| **K2** assembly granularity | `tfMulOk_of` (table checks + `∀ k < M` coefficient blocks + remainder block ⇒ `tfMulOk`), `pairCellOk_of` (the 27 conjuncts ⇒ `pairCellOk`), `all_range_of` | `Assembly.lean` |
| **K3** state parts at named constants | The probes already do: every node, list and table is its own `def`, and statements name them. The production assembly must keep that: one constant per node family and table, `PairData`'s fields naming them, and per-conjunct theorems stated at the constants. Recorded for the production step. | this handoff |
| **K4** the ramp at the worst layout | Measured on the box (281 × 41) and on the window (561 × 81, 352 bits): `Ramp_dx2_0`, `RampW_dx2` | below |
| **K5** `partOk` scaling | Fine at `M = 84` and at `M = 210`. A sorted-code check beyond that. | noted |
| **S7** `SRep.ramp` in the landed namespace; docstring overstating the derivative | Renamed `PackedTF.SRep_ramp`. The docstring now says only the slot-sum identity is proved. | `Ramp.lean` |
| **P1** receipts not committed | committed: `docs/campaign/studies/HD-LAYER/` | below |
| **P2** kernel tests of the node blocks | `BlockTests.lean` (generated by `gen_block_tests.py`): positive and one-ulp negative cases for `tfCoefOk`, `tfCoefOkB`, `tfAddOk`, `tfAffZOk`, `tfScaleZOk`, `candPinOk`, `tfRadOk`, `tfInvOk`, `tfSqrtOk`, `tfBoundOk`. 21 theorems; default build, 2.3 s. | `BlockTests.lean` |
| **P3** what is not built | unchanged, stated below | |

## Checks and their output

- **Builds.** One module at a time:
  `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 nice -n 5 lake build <M>`. While the probe
  runners were active, they were paused between probes for each build, so only one Lean process ran at a time.

  | module | build |
  |---|---:|
  | `PackedTF.Mono` | 1.7 s |
  | `PackedTF.Block` | 2.6 s |
  | `PackedTF.Model` | 1.2 s |
  | `PackedTF.Pair` | 1.6 s |
  | `PackedTF.Ramp` | 2.2 s |
  | `PackedTF.Kepler` | 1.4 s |
  | `PackedTF.Fast` | 1.7 s |
  | `PackedTF.Assembly` | 1.9 s |
  | `PackedTF.Tests` | 1.1 s |
  | `PackedTF.BlockTests` (21 `decide +kernel` tests) | 2.3 s |

  - Every module: 0 errors and 0 warnings in its own file.
  - The default-build cost of the layer is about 20 s of elaboration.
  - Every new module imports only modules already in the default build (`Packed.JetWit`, `Packed.JetIngest`,
    Mathlib's `Contracting`).
- **Lint** (`scripts/lint_sources.sh`):
  - `check_lean_modules: PASS (4425 Lean files)`, the frozen-anchor guard OK, its 25 tests OK;
  - no `sorry`/`axiom`/override; no line over 100 columns.
  - Its last step (ABI hashes) stops on `object file … KAM/Frozen/…/IsSpatialMovingSolutionOn.olean does not exist`.
    The worktree's seeded `.lake` lacks 170 frozen oleans; none of them is touched or imported by this branch (one
    was built to confirm, `AngularMomentum3`). Environmental, not a source finding.
- **Axioms.** `lake env lean` on a scratch file. All main results depend on `[propext, Classical.choice, Quot.sound]`;
  `weightRevB_eq` depends on `[propext]` only.

  ```
  'KAM.CertificateSharp.PackedTF.pairCellOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.pairCellOk_of' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfMulOk_of' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfMul_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.TFRep.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.partOk_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfCoefOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfAddOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfAffZOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfScaleZOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfInvOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfSqrtOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfBoundOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.TFModel.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.TFModel.cand' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.candPinOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.TFModel.candPin' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.weightRevB_eq' depends on axioms: [propext]
  'KAM.CertificateSharp.PackedTF.tfCoefOkB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfAddOkB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.tfScaleZOkB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.SRep_ramp' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.PCRep.ramp' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.TFRep.fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KAM.CertificateSharp.PackedTF.kepler_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **One-ulp attacks** (generated probes, `= false` decided by `decide +kernel`). On the HD 11964 slice:
  - `Attack_coef` (an export radius one ulp low);
  - `Attack_rad` (a product remainder);
  - `Attack_sqrt`, `Attack_inv` (the witness remainders);
  - `Attack_bound` (`η` one ulp below the computed bound).

  All five decide `false`. On toy nodes, the ten `…_bad` theorems of `BlockTests.lean` (one per block) decide
  `false` too.

## The cell format (for the cover lemma, HD11964-CELLS)

**Choice: the producer's polynomial data in the cell variables.** The layer never sees physical coordinates: every
model is a function of `(θ, u)` on `T_ρ × D(1)`. A non-diagonal cell map therefore changes nothing in the kernel
check.

**A cell `k`** (exact rationals):
- the centre `c_k ∈ ℚ⁶`;
- the matrix `M_k ∈ ℚ^{6×6}`, diagonal except an exact rotation block in `(ξ_b, η_b)`:
  `M_k|(ξ_b, η_b) = R(cos, sin) · diag(h_ξb, h_ηb)` with `cos² + sin² = 1` exactly;
- the variable order `u = (u_Λc, u_Λb, u_ξc, u_ηc, u_ξb, u_ηb)`, and the cell `x = c_k + M_k u`, `|u_j| ≤ 1`;
- the angles `θ = λ/2π`, characters `e^{2πi k·θ}`; the slow variables are those of the LP chart
  `w = ((λ, ξ), (Λ, η))`.

**The producer** expands every function in `u` through that map.
- `tf_cell.py --rot_b=cos,sin` puts the rotation into the jets (`ξ_b, η_b = c + R diag(h) u`), so every Taylor
  coefficient handed to the kernel is a coefficient of `u^m`.
- `prod2_hp.py`'s generators must be expanded the same way: the same `c_k`, `M_k`, and `u` order.

**Lean** (`Assembly.lean`):
- `cellMap c Mx u = fun i => c i + Σ_j Mx i j · u j` (rational entries);
- `TFModel.bound_of_cellMap`: a model, in the cell variables, of `θ, u ↦ F θ (cell u)` and its passing
  `tfBoundOk` give `‖F θ x‖ ≤ η` for every `x = cell u`, `u ∈ D(s)`;
- `TFModel.bound_of_cell`: the same at real points, `x = cellMap c Mx u` with `|u_j| ≤ s`.

**The cover lemma (kamx-hd11964).** For every point of the region, or of its rotation representatives, there is a
cell `k` and a real `u` with `|u_j| ≤ 1` and `x = cellMap c_k M_k u`, so `u = M_k⁻¹(x − c_k)`; then
`bound_of_cell` applies. The leaves' models are hypotheses about `θ, u ↦ chart(c_k + M_k u)`, i.e. the composed
functions, whatever `M_k` is.

## Owner rulings (orchestrator, 2 November 2026)

- **`P = 64` is adopted for the HD 11964 cover.**
  - `P = 128` cannot run at the worst cell: its window exceeds the kernel's `2^24`-bit `Nat.pow` cap.
  - The evidence that `P = 64` loses nothing: `plan-summary-p64.json` against `plan-summary-full.json`.
    Same cell, same box: every model's remainder agrees to 5·10⁻¹³ relative, identical at the printed digits (`dx 5.02e-3`, `dx² 5.83e-2`,
    `r₂ 0.113`, `s 0.318`, `y 0.142`, `f 0.394`), and `f`'s bound `η = 1.526` in both. The remainders are
    Taylor-truncation dominated.
  - `P = 64` also costs ×0.47 (CPU and kernel) and ×0.55 memory (the like-for-like table).
- **The balanced weight table stays in the new additive module `PackedTF/Fast.lean`**, with its equality proof
  (`weightRevB_eq`), used by this layer only. No edit to the landed `Norm.lean`.
- **The go/no-go on the full 10³-yr run is Scott's.** The orchestrator's estimate for the fitted 50-cell cover,
  optimized, is ≈ 400–620 CPU-h.

## What is not done, and what is only estimated

- **The full order-2 cell is not run.** The measured part is the pair function `f`, the two-angle core of the
  chart part of a cell. The five identity terms of `HD11964-P2B` (generators `χ₁`, `χ₂`, their ramps and brackets)
  are estimated from the census, not measured.
  - At the measured rates, the whole order-2 cell is ≈ 44 (as measured) to ≈ 13.5 (`P = 64`, merged probes) CPU-h of serial kernel processes.
  - That did not fit tonight's window together with building the layer. Under one-Lean-process-at-a-time, the
    order-2 cell alone would take ≈ 14–44 h of wall time.
- **The leaves are given, not checked.**
  - The chart outputs `dx, dy, Px, Py` enter as hypotheses of `pairCellOk_sound` (`hdx … hpy`).
  - Their radii (rounding plus Fourier tail) and Taylor remainders are producer estimates (`tf_slice.py`,
    `leaves`).
  - Checking them needs the Kepler witness's kernel part (not built) and the one-angle chart program. That program
    is cheap: one-angle products, thin layouts.
- **The production assembly is not built**, as for LG00's packed chains (V2-PACKED §12.11).
  - Every probe is a separate theorem over probe-local copies of the book and of its nodes.
  - The single theorem `pairCellOk … = true` over all blocks, with the nodes in a shared data module, is not
    built. It would be the conjunction of the probes' statements, plus the identity of each imported node with
    an earlier export (checked here by construction in the generator, not in Lean).
  - The remainder, witness and bound probes take their nodes with the packed value replaced by `⟨0, 0⟩`. They read
    only `r` and `nb`. In the assembly they would read the shared nodes.
- **The closed-form ramp, the `u`-derivative Cauchy lemma, the order-2 identity program and the cover** are not
  built.
- **The cover** (HD11964-COVER-D, orchestrator relay).
  - The run will use `d = 1/500` (margin ≈ 4.1); `η` may be 68× (c) and 146× (b) worse and still pass.
  - So the **range bound of `F_b − Λ_b` is the critical quantity of the cell check**. In this layer it is
    `tfBoundOk` on the model of `F_b − Λ_b − mid` over the cell, with `lo, hi = mid ∓ η`.
  - The model's remainder, Taylor-truncation dominated here, sets it: cell size, not precision.
  - The 100-cell cover's worst grid is 544 × 64 (`e_c ≈ 0.66`); see owner question 2.
- **Cell size** (kamx-hd11964's finding on this cell, `2cb2fdaf`). The degree-3 Taylor norms of the order-2 terms
  `T₄`, `T₅` do not decay in `(ξ_c, η_c)` at design §8's radii (`h ≈ 0.3 R`). Radii divided by 4 give
  `η_c ≈ 1.7·10⁻⁹` (*estimated*). Near the worst corner the cells therefore shrink about 4× in two directions: up
  to 16× the design's cell count there. The extrapolation below shows both counts.

## Owner questions (the conservative option is taken; nothing blocked)

1. **χ form** (`HD-LAYER-interface.md` §1). Globally polynomial `χ_j` (exact per-cell re-expansion, accuracy
   cost) or exact-projection `χ_j` with per-cell remainders (needs the Cauchy lemma)? Taken: undecided. The
   format covers both.
2. **Precision: `P = 64` for the production cover (recommended; a decision for the owner).**
   - **`P = 128` cannot run at the cover's worst cell.** HD11964-COVER-D's worst grid is 544 × 64 at
     `e_c ≈ 0.66`: a box of 363 × 43 and a product window of 725 × 85 = 61,625 slots. The kernel refuses `Nat.pow`
     beyond `2^24` bits, so slots must be ≤ 272 bits. `P = 128` needs ≈ 352-bit slots (21.7 Mbit windows);
     `P = 64` needs 224 bits (13.8 Mbit, fits).
   - **`P = 64` loses nothing measurable here.** At `P = 64` every radius of the slice is identical to `P = 128`
     (`plan-summary-p64.json`). The remainders are Taylor-truncation dominated (≥ 10⁻³ relative), not rounding
     dominated, and the order-2 identity terms need only `O(1)` relative accuracy.
   - **It is also cheaper:** ×0.47 in CPU and kernel time, measured.
   - The alternative at `P = 128` is to split the box in `k_c` and pay the cross terms.
   - Taken: the brief's `P = 128` is the baseline of the measurement; `P = 64` is measured as a comparison
     (above).
3. **The 4 GiB cap and the packed norm.** In the generated form, product and linear blocks peak at 3.4–4.3 GB
   and 196 of 412 probes are OOM-killed. The cause, measured, is the window weight table, which `rowsPack` builds
   by accumulation.
   - `Fast.lean` (new, beside `Norm.lean`, no edit there) builds the same table in balanced form. Every
     OOM-killed probe then passes, at ≈ half the memory.
   - Question: should the landed packed engines (LG00's jet chain, V2-PACKED) adopt `weightRevB` too? It is a
     one-line change in `Norm.lean`, which this campaign must not touch. Taken: not proposed as an edit; the
     B-variants live in `PackedTF`.
4. **Ramp.** The list walk is not viable at the worst box (measured). Taken: the closed-form masked ramp is the
   next build item (design given above).

## Suspected errata and deviations

- **Pinned sources:** none found.
- **Deviations:**
  - The cell's polydisc radii are design §8's (`0.3 R`); kamx-hd11964 finds them too large for the order-2 terms
    (above).
  - The measured program is the pair function, not the full order-2 cell (brief B.2–3 asked for one order-2
    cell): see above.
  - Witness candidates are float64 grid jets refined by exact Newton steps in the mirror. Candidates need not be
    accurate for soundness; their residuals are checked.
  - `P = 128` is the baseline as briefed.

## Resume after reboot (05:00 UTC Mon 2 Nov: /tmp is wiped)

- **Everything needed is committed on `hd-layer`, or copied to `~/kam-data/hd11964/hd-layer/`.**
  - Committed: Lean, scripts, this handoff, the receipts in `docs/campaign/studies/HD-LAYER/`.
  - Copied: the chart data `cell.json` and `cell80.json`, the plans, the producer logs, and the raw receipts
    tarball `receipts.tar.gz`.
- **The probes are not kept** (≈ 1.6 GB of generated literals). They are deterministic; regenerate with:
  ```
  cd applications/hd11964/scripts
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10 \
    python3 -I tf_cell.py OUT/cell.json --Kc=140 --Nc=512 --Kb=20 --Nb=64          # 18 s
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 nice -n 10 \
    python3 -I tf_slice.py OUT/cell.json OUT/full --newton=2 --width=352 --attacks   # ~50 min
  # interior cell: tf_cell.py --Kc=80 --Nc=384 --ec=0.5915 --h_xc=3/500 --h_ec=3/500; tf_slice.py --newton=1
  # P = 64: tf_slice.py … --P=64 --lb=70 --width=224
  ```
- **Run the probes** one at a time, 4 GiB cap: `python3 -I scripts/packed_tf/run_plan.py run OUT/full LOG`. It skips
  probes whose receipt exists.
  - `make_fast.py` turns probes into their balanced-table form (`Fast.lean`).
  - `split_probe.py` splits a probe the cap OOM-kills.
  - `merge_probes.py` merges probes.
- **Summaries:** `run_plan.py sum OUT/full LOG --csv=… --json=…`, then
  `extrapolate.py OUT/full LOG applications/hd11964/validation/product-census.json --scenario=id2:84:88:40040`.
- **Next steps** (in order):
  1. the `u`-derivative Cauchy lemma;
  2. the `χ*` enclosure: the homological residual through the ramp and an `ω(Λ)` Taylor model;
  3. the closed-form ramp;
  4. the five-term program of `HD11964-P2B` as one `cellOk` (`pairCellOk`'s pattern);
  5. the Kepler witness's kernel part;
  6. the shared data module plus the assembly theorem;
  7. the cover.

