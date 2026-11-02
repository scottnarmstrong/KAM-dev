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

## The diagnostic (running)

`--fwd-slow` emulates forward-mode slow derivatives. Each derivative model gets a per-mode remainder equal to the
input's per-mode *relative* remainder times the derivative's own per-mode size, times `D + 2`. Those are the
remainders a slow-direction forward mode (product and chain rules through the program) would carry.
- If `η` then falls under the budget, the way forward is design A plus forward-mode slow derivatives. That is close
  to row C of the scope (5–10× the products).
- If it does not, the input remainders themselves (a P and `χ` relative remainder of about 1%) are too large. The
  fix is then a higher Taylor degree for the pair function and the witnesses.

The figures will be appended here.

## Files

- `applications/hd11964/scripts/tf_order2m.py`: the majorant mirror, with the `--fwd-slow` and `--zero-Prem`
  diagnostics.
- Results: `~/kam-data/hd11964/hd-layer/order2m-c{49,28}.json` and `.log`, plus the diagnostics `order2mf-*`.
