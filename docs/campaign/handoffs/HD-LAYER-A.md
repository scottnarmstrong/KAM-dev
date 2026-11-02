# Handoff HD-LAYER-A (design A: the majorant mirror contradicts the estimate; stopped before any build)

Worker kamx-hd-layer, branch `hd-layer`, 2 November 2026.

**Owner decision** (Scott, about 13:40 UTC): build design A, in this order.
1. First, the #49 majorant mirror.
2. If it confirms `η` well under the budget, implement.
3. If it contradicts the estimate, stop and report.

**Status: stopped. The mirror contradicts the estimate.**
- No Lean was written or built for design A, and no statements were drafted.
- The mirror and its diagnostics are Python only, run under the 8 GiB cap with `OMP_NUM_THREADS=1`.

## The mirror

`applications/hd11964/scripts/tf_order2m.py` (commit `27918686`, diagnostics added after). The method:
- It runs the same program as the rehearsal on the same bit-exact nodes.
- Every scalar remainder is replaced by a **per-mode majorant**: a window array, combined by FFT convolutions.

| operation | majorant rule |
|---|---|
| products | by degree classes |
| angle derivatives | `|k_i|` times the majorant: no Cauchy |
| slow derivatives | Cauchy per mode, `/(1 − s)` |
| tails | masks |
| `sqrt`, `inv` | majorant Neumann bounds |
| `χ₁`, `χ₂` | per-mode Taylor tails plus the homological witness `ρ / |k·ω|` on `S` |

**Results** (sup bounds on the real cell; P = 64, `s = 7/8`):

| cell, planet | `a₁` | `a₂` | `a₃` | `a₄` (poly) | `a₅` (poly) | **`η`** | scope estimate of `η` |
|---|---:|---:|---:|---:|---:|---:|---:|
| #49 c | 4.5e-9 | 5.5e-7 | 4.0e-8 | 6.7e-5 (4.6e-10) | 1.7e-4 (3.3e-9) | **1.5e-4** | 2.9e-9 – 4.0e-9 |
| #49 b | 2.0e-11 | 6.0e-8 | 2.4e-10 | 2.6e-4 (1.4e-10) | 1.0e-3 (6.6e-10) | **7.7e-4** | 5.4e-10 – 7.3e-10 |
| #28 c | 1.2e-12 | 6.0e-8 | 1.6e-11 | 5.9e-5 (7.6e-11) | 1.6e-4 (5.2e-10) | **1.4e-4** | 4.0e-10 – 6.6e-10 |
| #28 b | 4.1e-13 | 2.0e-8 | 5.3e-12 | 1.1e-3 (8.0e-11) | 3.3e-3 (4.6e-10) | **2.8e-3** | 3.5e-10 – 5.8e-10 |

- **The budget is `2.7·10⁻⁷`.** Design A as scoped misses it by 500× to 10⁴×.
- **What improved:**
  - against the Cauchy-only rehearsal, `a₅` drops by about 400×: from 0.062 to 1.6e-4 on #28 c, and from 9.7e-3 to 1.7e-4 on #49 c;
  - `a₁` and `a₃` are now close to their true size.
- **The polynomial parts are right**, as before.

## Why the estimate was wrong

1. **The per-mode remainders are small, as estimated.** The pair function's majorant sums are 0.0028 (#49) and
   0.0070 (#28), against `ℓ¹(f)` = 0.76 and 0.59. That is a relative 0.4% and 1.2%. The node-radius mass is
   `~4e-14` and the tail `~1e-17`.
2. **The slow-variable Cauchy step is not mild, contrary to the scope note.**
   - It bounds `∂_{v_j} R` per mode by `ρ_k/(1 − s)`, i.e. by about `8 ε |P|`.
   - The true `∂_{v_j} P` is much smaller than `|P|` in the weakly varying directions.
   - The bracket constants `1/(R₀ h_ξ h_η)`, up to about `3·10⁴` for `(ξ_c, η_c)`, then turn the difference into
     orders of magnitude.
   - The scope note assumed the slow-derivative error is about `8 ε` relative to the derivative itself. It is
     relative to the function.
3. **The `χ*` witness amplifies too.** `ρ_P,k/|k·ω|` on `S` puts about 1% of `χ₁` (more at the small divisors
   `|k·ω| ≈ 0.18`) into its remainder. That remainder is then slow-differentiated twice inside `T₅`.

## The diagnostic: design A plus forward-mode slow derivatives (emulated)

`--fwd-slow` emulates forward-mode slow derivatives. Each derivative model gets a per-mode remainder equal to the
input's per-mode *relative* remainder times the derivative's own per-mode size, times `D + 2`. Everything else is as
in design A. The rule is a heuristic emulation: a real forward mode carries its own product-rule remainders.

| cell, planet | `a₁` | `a₂` | `a₃` | `a₄` | `a₅` | **`η`** | against the 2.7e-7 budget |
|---|---:|---:|---:|---:|---:|---:|---:|
| #49 c | 4.5e-9 | **5.0e-7** | 2.0e-9 | 7.0e-8 | 1.9e-7 | **6.8e-7** | 2.5× over |
| #49 b | 2.0e-11 | 5.8e-8 | 7.3e-11 | 7.0e-8 | 2.0e-7 | **2.3e-7** | 0.86× |
| #28 c | 1.2e-12 | 6.0e-8 | 1.4e-12 | 1.4e-8 | 4.1e-8 | **9.4e-8** | 0.35× |
| #28 b | 4.1e-13 | 1.8e-8 | 4.9e-13 | 1.2e-7 | 2.7e-7 | **2.8e-7** | 1.03× |

**Reading.**
- Forward-mode slow derivatives remove most of the loss: `η` falls 10³–10⁴× from design A as scoped.
- That leaves `η` *at* the budget, not well under it.
- What remains is the input remainders, propagated without any amplification step:
  - the pair function's per-mode relative remainder: 0.4% overall on #49 and 1.2% on #28, but 0.4–1.5 in the modes
    beyond 80 on #49 (e_c 0.66);
  - the `χ*` witness through the small divisors;
  - the bracket truncations.
- `a₂` on #49 c, the tail of `G₂`'s remainder beyond `S`, is that high-mode remainder.

## Options (for Scott; nothing built)

| option | `η` (from the mirror) | per-cell cost (est.) | Lean (est.) | verdict |
|---|---|---:|---:|---|
| A as scoped (angle majorants, slow Cauchy) | 1e-4 – 3e-3 | 11 / 18 CPU-h | ≈ 1800 | fails by 10³–10⁴× |
| A + forward-mode slow derivatives (`P` to order 2, `χ₁` to order 3) | 9e-8 – 7e-7 | 50–150 CPU-h | ≈ 2500–3000 | at the budget, no margin (#49 c 2.5× over) |
| … + Taylor degree 4 for the pair function and the leaves (M = 210) | ~ /10–/30 on the remainder parts (estimated) | ≈ 300–900 CPU-h | + producer | margin ×5–10; cover ≈ 15k–45k CPU-h |
| … + halved cells in `(ξ_c, η_c)` instead of degree 4 (×4 cells) | ~ /10 (estimated) | ×4 cells | + producer | cover ≈ 10k–30k CPU-h |
| relax the target: a larger `d` or a shorter `T` (the budget is `d/(margin·T)`) | unchanged | as row 2 | as row 2 | the owner's / orchestrator's call (kamx-hd11964's numbers) |

**My recommendation:** do not build design A as scoped. A certified order-2 cell check at degree 3 meets the
2.7·10⁻⁷ budget only with forward-mode slow derivatives, and then without margin on the worst cell. Getting margin
costs one to two orders of magnitude more CPU for the full cover. The decision is Scott's.

## Files

- `applications/hd11964/scripts/tf_order2m.py`: the majorant mirror, with the `--fwd-slow` and `--zero-Prem`
  diagnostics.
- Results: `~/kam-data/hd11964/hd-layer/order2m-c{49,28}.json`, `order2mf-c{49,28}.json` and `.log`. Copies are in
  `docs/campaign/studies/HD-LAYER-PIECES/order2m*-c*.json`.
