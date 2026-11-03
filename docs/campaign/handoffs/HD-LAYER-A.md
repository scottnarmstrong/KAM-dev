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

## METHOD-SCOPE (owner request, ~16:00 UTC): certification routes, from the engine side

No Lean was built. Only Python mirrors ran (8 GB caps, `OMP_NUM_THREADS=1`). Labels: **[m]** measured (kernel or
bit-exact mirror), **[mm]** measured in the majorant mirror (an estimate of a certificate's bound), **[e]** estimated.
kamx-hd11964's METHOD-SCOPE (`HD11964-PROD-G.md` on `hd11964-p2`) covers the analysis side. This note adds the
engine's numbers and one new measurement: the order-1 rate.

### Engine facts

- **Kernel cost at P = 64** [m].
  - The pair-function cell, built as a single production theorem: 0.75 CPU-h (#28) and 1.13 CPU-h (#49).
  - Unit costs: coefficient blocks 1.25–1.5 s + 0.75–2.4 s per conjunct + 0.19–0.21 s per pair; linear blocks
    0.9–1.4 s per conjunct; ramp 1.0–1.8 s; tail 0.6–1.4 s; assembly about 10 s.
  - Every process stays ≤ 4 GiB (the linear groups need ≤ 10 conjuncts at #49's box); the 2^24-bit numeral cap
    holds up to #49's window (725 × 85 × 224).
- **The order-2 program (Cauchy version, as rehearsed)** [e from m]: 8–14 CPU-h per cell.
- **Forward-mode slow derivatives** (design A + forward mode) [e]:
  - P's first slow derivatives through the chain rule: `∂_u P = Σ (∂f/∂x)(∂x/∂u)`, the Cartesian gradient times
    the single-planet leaf derivatives. That is about 30 products, against about 90 for a generic forward mode.
  - The differentiated homological witnesses for `χ₁`'s slow derivatives (about 28 θ-constant `ω` products and
    ramps).
  - The brackets of `B₁`'s slow derivatives (about 96 products).
  - About 3.6× the products: **35–60 CPU-h per cell [e]**, 1.8k–3k CPU-h for 50 cells.
  - Lean: design A's majorants (about 1800 lines [e]) plus forward mode (about 700–1200 [e]).

**The order-1 rate** [mm] (new). `{F₁, H} = −T₁ + {D_i χ₁, P}`, with forward-mode slow derivatives:

| cell | `{D_iχ₁, P}` polynomial part (c / b) | `η₁` certified (c / b) | 10³ yr (2.7e-7) | 10² yr (2.7e-6) |
|---|---:|---:|---|---|
| #49 | 1.14e-6 / 1.9e-7 | 2.1e-6 / 1.4e-6 | fails, already in the polynomial part | margin 1.3× / 1.9× |
| #28 | 2.4e-7 / 1.7e-7 | 5.8e-7 / 1.5e-6 | fails | margin 4.7× / 1.8× |

Order 1 is cheaper (about one third of order 2's products [e]) but too thin even at 10² yr. **Order 2 is needed.**

### The candidates (engine view)

| # | route | engine verdict | kernel / Lean |
|---|---|---|---|
| 1 | adaptive refinement of slow cells at the worst cells | Each halving in two variables gives about ×4 cells. It cuts the remainder parts by `(1/2)^{D+1}` ≈ /16 at best [e], and needs forward mode anyway (design A alone stays 10³× over). Planet b is marginal in every slab [mm on #28 b, #49 b], so refinement would be everywhere for b. | ×4 cells where refined; no new Lean (plan data) |
| 2 | smaller region | Engine side: fewer and cheaper cells (smaller Fourier boxes at lower `e_c`; #28's box is 4.0 Mbit against #49's 6.9). Statement side: kamx-hd11964 shows the AMD region cannot shrink (2a) and that per-planet `e` bounds are row 7. | − |
| 3 | order-3 normal form | One more bracket level propagates the remainders deeper: products and remainder growth both rise. Not useful: the order-2 rate is already ≥ 135× under the budget. | ×2–3 products [e] |
| 4 | grid in slow variables + Lipschitz / second-derivative bounds | Exact point jets have no slow Taylor remainder, which is attractive. But the bound between points needs the rate's derivatives over the cell, i.e. the same remainder propagation, and a 6-D grid costs `n⁶` point programs, each like a degree-4 program. | ≫ row 6 |
| 5 | validated integration, or a hybrid | 10³ yr is ≈ 9.6e3 orbits of c and 190 of b [m, model `ω`] (≈ 5e5 Taylor-model steps). The packed layer is a Fourier-in-angle engine, not a time stepper: a kernel validated ODE layer is new work (≥ 5–10k lines [e]), and the region of initial conditions needs many boxes. | not viable in the kernel |
| **6** | **T = 10² yr, order 2, forward mode, current cover** | **Measured headroom.** Margins on the measured cells: #49 4.0× / 11.7×, #28 29× / 9.7× (c / b; against 2.7e-6). The per-slab check is below. | 35–60 CPU-h per cell [e]; Lean ≈ 2500–3000 [e] |
| 7 | (kamx-hd11964) secular confinement for 10³ yr | Engine: same blocks; the integral `Γ_c` adds one observable model. b needs refinement (row 1) at 10³ yr. | as row 6, plus b-cells ×4 [e] |
| 8 | Jacobi chart | Engine: the packed layer is chart-agnostic; only the leaves change (a new `tf_cell` chart). Gain on b: ≈ α⁻² ≈ 200 [e, kamx]. | producers only on the engine side |

### Recommendation (engine)

**Row 6, with order 2:** `T = 10²` yr, design A majorants plus forward-mode slow derivatives, on the current cover.
It is the only route with measured headroom. It re-uses every built block (closed-form ramp, mask, products,
production assembly). The new engine work is the per-mode majorants and forward mode. The per-slab check
(kamx-hd11964's request) follows.

### The per-slab check at T = 10² yr (kamx-hd11964's request): forward-mode mirror, one cell per slab

The cells:
- per slab, the float-worst cell of kamx-hd11964's 50-cell table (`cover2-fit-k0.2-d2e-3.json`), with one
  exception: slab 2 re-uses the measured #28, whose float `η` is within 1% of the slab-worst #27;
- each run is `tf_order2m.py --fwd-slow`, serial, under `systemd-run --user --scope -p MemoryMax=8G` with
  `OMP_NUM_THREADS=1`.

The budgets: 2.7·10⁻⁶ at 10² yr, and 2.4·10⁻⁶ after the `F − G` width. Labels: **[mm]** majorant mirror (the
certificate's estimated bound), **[m]** float term-by-term (kamx-hd11964).

| slab | cell (`e_c` max) | `η_c` [mm] | float `η_c` [m] | margin c (2.7e-6 / 2.4e-6) | `η_b` [mm] | float `η_b` [m] | margin b (2.7e-6 / 2.4e-6) |
|---|---|---:|---:|---:|---:|---:|---:|
| 0 | #0 (0.25) | 1.89e-07 | 1.03e-10 | 14.3× / 12.7× | 3.10e-07 | 1.80e-10 | 8.7× / 7.7× |
| 1 | #16 (0.34) | 6.32e-08 | 1.58e-10 | 42.7× / 37.9× | 2.17e-07 | 2.02e-10 | 12.4× / 11.1× |
| 2 | #28 (0.42) | 9.45e-08 | 2.65e-10 | 28.6× / 25.4× | 2.78e-07 | 2.32e-10 | 9.7× / 8.6× |
| 3 | #36 (0.50) | 1.61e-07 | 4.79e-10 | 16.8× / 14.9× | 6.20e-07 | 2.98e-10 | 4.4× / 3.9× |
| 4 | #42 (0.57) | 3.39e-07 | 8.75e-10 | 8.0× / 7.1× | 1.18e-06 | 3.74e-10 | 2.3× / 2.0× |
| 5 | #46 (0.64) | 7.70e-07 | 1.58e-09 | 3.5× / 3.1× | 1.58e-06 | 4.36e-10 | 1.7× / 1.5× |
| 6 | #49 (0.66) | 6.75e-07 | 1.98e-09 | 4.0× / 3.6× | 2.31e-07 | 3.84e-10 | 11.7× / 10.4× |

**Reading.**
- **Every cell passes at 10² yr.** The smallest margins are all on the high slabs:

  | slab, planet | margin (2.7e-6 / 2.4e-6) |
  |---|---:|
  | slab 5 (#46), b | **1.7× / 1.5×** |
  | slab 4 (#42), b | 2.3× / 2.0× |
  | slab 5 (#46), c | 3.5× / 3.1× |

- **Planet b's loss (certified/float) grows with the slab:** about 1700 (slab 0), 1100–1200 (slabs 1–2), 2100
  (slab 3), 3200 (slab 4) and 3600 (slab 5), but 600 at the slab-6 disc. kamx-hd11964 extrapolated 600–1200.
  Planet c's loss is about 340–490 above slab 0 (1800 at slab 0, where its rate is small).
- **The margins are estimates.**
  - The forward-mode remainder rule is emulated: per mode, the input's relative remainder × the derivative's own
    size × `(D + 2)`. A real forward mode carries its own product-rule remainders and could land within about a
    factor 2 either way.
  - Only one cell per slab was run, the worst by float `η`. A cell's certified/float loss for b also depends on its
    frame and its b-half-widths, so another cell in slabs 4–5 could be tighter.
- **For the build decision.** Row 6 at 10² yr holds on every slab, but with only about 1.5–2× room for planet b on
  slabs 4–5. Before the full run, those two slabs need all their cells mirrored (4 + 3 cells), or the b-cells of
  slabs 4–5 halved (an estimated /4–/8 on b's remainder parts).
- **Run note.** #46 was OOM-killed at 8 GiB during planet b: the mirror kept the slice's models alive. It was fixed
  (`tf_order2m.py` frees them) and planet b was re-run alone (`--planets=1`, 5.9 GB peak). Planet c's figures come
  from the first run (`order2mf-c46.json` records both).


## HD-SLAB45 (orchestrator, 3 November 2026): all cells of slabs 4–5 at T = 10² yr, as they are and with planet b halved

The run:
- Python only, no Lean. Every run used `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` with
  `OMP_NUM_THREADS=1`, one at a time.
- Order 2, design A plus emulated forward-mode slow derivatives, in the `F − G` form (row 6).
- Budgets: 2.7·10⁻⁶ at 10² yr, and 2.4·10⁻⁶ after the `F − G` width.
- Labels as in METHOD-SCOPE: **[m]** measured, **[mm]** majorant mirror (an estimate of a certificate's bound),
  **[e]** estimated.

### Answer

- **Cells as they are (#42–#48).**
  - Against 2.7·10⁻⁶, every cell reaches margin ≥ 2.
  - Against 2.4·10⁻⁶, every cell but one does. #47 has **2.17× / 1.93×**, limited by planet b (`η_b = 1.25·10⁻⁶`)
    [mm, float mirror].
  - The other slab-5 cells and slab 4's #43/#44 have about 3.0×; #42/#45 have 6.1×.
- **Planet b halved (28 sub-cells).** Every sub-cell reaches **≥ 9.8×** against 2.4·10⁻⁶ [mm, float].
  - Halving b's `(u_r, u_t)` cuts `η_b` by 7–20× and `η_c` by 1.7–2.5×.
  - Every worst sub-cell is limited by planet c.
- **The figures above assume the packed rounding is negligible** (the float mirror below).
  - The bit-exact mirror is P = 64 with scalar rounding radii, and it over-counts them. It puts `η` 1.9–3.0× higher
    on #42 and #46 [mm]: margins 2.3× / 2.0× (#42) and 1.7× / 1.5× (#46).
  - A literal P = 64 build would lie between the two mirrors. It would put several unhalved slab-4/5 cells under 2×
    [e].
  - **Halving holds under the bit-exact mirror too.** On s22 (#47's float-worst sub-cell; 2 h, 6.5 GB max RSS),
    the bit-exact mirror gives `η_c = 5.65·10⁻⁷` and `η_b = 1.09·10⁻⁷`, so **4.8× / 4.2×** [mm].
  - The other sub-cells have float `η` ≤ s22's, so they are estimated at ≥ 4× under the bit-exact mirror as well
    [e].
- **What halving costs.** Each halved cell becomes 4 cells.
  - Halving all of slabs 4–5: +21 cells (7 → 28).
  - Halving only #47: +3 cells.
  - A sub-cell keeps its parent's Fourier box (set per slab by `e_c`), so its kernel cost is the parent's: 35–60
    CPU-h [e] (METHOD-SCOPE).
  - So +21 cells cost **0.7k–1.3k CPU-h** [e], and the cover grows from 50 to 71 cells (1.8k–3k → 2.5k–4.3k CPU-h
    [e]). Halving only #47 costs **105–180 CPU-h** [e].
  - The producers are cheap [m]: per cell, chart 15 s, generators 4.9–7.2 CPU-min, float mirror 37 s. This run
    (33 cells) took 3.3 CPU-h of generators and 0.34 CPU-h of mirror, 4 h 13 min wall.
- **Recommendation (engine).** Handle the rounding before halving anything; see the options below the tables.
  - With the rounding handled, slabs 4–5 need no halving against 2.7·10⁻⁶.
  - Against 2.4·10⁻⁶, only #47 needs it (+3 cells), or 1.93× is accepted.
  - Halving all of slabs 4–5 buys about 10× margin for +21 cells.
  - If P = 64 stays as it is, halving all of slabs 4–5 is the measured route to margin ≥ 2 (s22: 4.2×, bit-exact).

### The cells

- **Slab cells.** #42–#45 (slab 4: chart box `K = 122 × 26`, grid 368 × 80) and #46–#48 (slab 5: `K = 165 × 21`,
  grid 496 × 64), from the fitted cover `cover2-plan-k0.2-d2e-3.json`. #42 and #46 are the per-slab runs above.
- **Sub-cells** (`slab45/subplan45.json`). Each cell is split into 4 by halving planet b's `(u_r, u_t)` in the cell's
  frame `(a, b)`:
  - centres `c₄' = c₄ + a h₄ σ_r/2 − b h₅ σ_t/2` and `c₅' = c₅ + b h₄ σ_r/2 + a h₅ σ_t/2`;
  - half-widths `h₄/2, h₅/2`;
  - sub-cell `s(4(p − 42) + q)`, with `q` running over `(σ_r, σ_t) = (−,−), (−,+), (+,−), (+,+)`.
- **Generators.** Each sub-cell has its own generators, made by kamx-hd11964's `prod2_hp.py`: a read-only copy of
  `hd11964-p2` at `d68b4609e` (the file hashes match). The mirror checks that the generator's cell equals the
  chart's; this held for all 28.

### The tables (float mirror, `--fwd-slow`)

| cell | slab | `η_c` | `η_b` | margin (2.7e-6 / 2.4e-6) | its 4 sub-cells, `η_c / η_b` (×10⁻⁸) | worst sub-cell, margin | `η` gain from halving (b, c) |
|---|---|---:|---:|---:|---|---:|---:|
| #42 | 4 | 1.51e-07 | 3.91e-07 | 6.91 / 6.14 | 8.0 / 2.8, 8.6 / 5.8, 8.6 / 2.3, 8.8 / 3.4 | 30.6 / 27.2 (s3, c) | 7, 1.7 |
| #43 | 4 | 2.35e-07 | 8.06e-07 | 3.35 / 2.98 | 8.5 / 5.8, 9.2 / 7.7, 9.1 / 4.5, 9.6 / 6.8 | 28.1 / 25.0 (s7, c) | 10, 2.4 |
| #44 | 4 | 2.35e-07 | 8.06e-07 | 3.35 / 2.98 | 9.2 / 7.7, 8.5 / 5.8, 9.6 / 6.8, 9.1 / 4.5 | 28.1 / 25.0 (s10, c) | 10, 2.4 |
| #45 | 4 | 1.51e-07 | 3.91e-07 | 6.91 / 6.14 | 8.6 / 5.8, 8.0 / 2.8, 8.8 / 3.4, 8.6 / 2.3 | 30.6 / 27.2 (s14, c) | 7, 1.7 |
| #46 | 5 | 3.97e-07 | 8.11e-07 | 3.33 / 2.96 | 21.8 / 4.4, 23.1 / 6.3, 22.9 / 3.0, 23.7 / 5.0 | 11.4 / 10.1 (s19, c) | 13, 1.7 |
| **#47** | 5 | 6.13e-07 | **1.25e-06** | 2.17 / **1.93** | 23.1 / 6.3, 23.1 / 6.3, 24.4 / 6.3, 24.4 / 6.3 | 11.1 / 9.8 (s23, c) | 20, 2.5 |
| #48 | 5 | 3.97e-07 | 8.11e-07 | 3.33 / 2.96 | 23.1 / 6.3, 21.8 / 4.4, 23.7 / 5.0, 22.9 / 3.0 | 11.4 / 10.1 (s26, c) | 13, 1.7 |

Notes on the tables:
- Every slab is mirror-symmetric: #42 = #45, #43 = #44, #46 = #48, with the sub-cells permuted accordingly. This
  matches kamx-hd11964's float table.
- `a₄ = {D_iχ₂, P}` and `a₅ = {{D_iχ₁, χ₁}, P}` carry `η`, in their remainder parts. For #47 b: `a₄` 6.05e-7,
  `a₅` 1.28e-6, both polynomial parts ≤ 5.5e-10.
- In the sub-cells these drop to 3.2e-8 and 6.1e-8.

### The float mirror, and why it differs from the bit-exact mirror

**The tool.** `applications/hd11964/scripts/tf_order2float.py` (new) is the float64 twin of `tf_order2m.py`.
- Same program, same blocks, same majorant rules, same forward-mode emulation.
- The polynomial parts are float Fourier arrays instead of packed nodes, and products are FFT convolutions.
- A cell takes 20–90 s instead of 1.5–2 h.

**The per-slab cells, both mirrors.** `η_c / η_b`:

| cell | float | bit-exact (P = 64) | ratio | where they differ |
|---|---|---|---:|---|
| #0 | 1.44e-7 / 1.57e-7 | 1.89e-7 / 3.10e-7 | 1.3 / 2.0 | `a₂` of c; `a₄`, `a₅` of b |
| #16 | 1.50e-8 / 9.46e-8 | 6.32e-8 / 2.17e-7 | 4.2 / 2.3 | `a₂` of c; `a₄`, `a₅` of b |
| #28 | 2.87e-8 / 1.32e-7 | 9.45e-8 / 2.78e-7 | 3.3 / 2.1 | the same |
| #36 | 5.96e-8 / 1.70e-7 | 1.61e-7 / 6.20e-7 | 2.7 / 3.6 | the same |
| #42 | 1.51e-7 / 3.91e-7 | 3.39e-7 / 1.18e-6 | 2.2 / 3.0 | the same |
| #46 | 3.97e-7 / 8.11e-7 | 7.70e-7 / 1.58e-6 | 1.9 / 1.9 | the same |
| #49 | 1.54e-7 / 1.57e-7 | 6.75e-7 / 2.31e-7 | 4.4 / 1.5 | `a₂` (c: 5.05e-7 against 2.5e-9; b: 5.8e-8) |
| s22 (#47 halved) | 2.44e-7 / 6.26e-8 | 5.65e-7 / 1.09e-7 | 2.3 / 1.7 | `a₂` only (c: 3.1e-7; b: 3.9e-8); `a₄`, `a₅` within 1.0–1.2× |

**The cause: the packed rounding radii, which the float mirror does not carry.**
1. **The rules agree.** On a small box, with the leaves' scalar mass matched, the two mirrors agree term by term
   within 1.00–1.29× (c) and 1.00–1.18× (b) [mm].
   - The box: #42's cell and generators, chart box 40 × 10, S = 26 × 6.
   - The leaves' mass there is 3.6·10⁻⁵, the Fourier tail at that box (`--f-mass`).
   - `η`: 1.21× (c), 1.07× (b).
2. **Not the box truncation.** With `--scalar-reduce` (a product's out-of-box part kept as a scalar radius, as on
   the packed nodes), nothing changes to three digits, on all 33 cells and on #49.
3. **Not the leaves' rounding.** With `--f-mass` (the bit-exact pair function's mass, 2–10·10⁻¹⁴, injected),
   nothing changes on #0, #36, #42, #46 or #49.
4. **The packed rounding.** It is absolute: fixed point at 2⁻⁶⁴, per coefficient.
   - In each bracket product it is multiplied by the bracket constant. For #42's `(ξ_c, η_c)` pair that is
     `1/(f² h_ξ h_η)` ≈ 3·10⁴.
   - It is carried as a scalar, so it passes whole through the `(1 − Π_S)` tail (into `T₂`) and is multiplied by
     2K at every ramp and by 1/(1 − s) at every slow derivative.
   - `--round=64` emulates it, crudely: 2⁻⁶⁴ per nonzero coefficient, with a base radius 8–25× the packed one (the
     pair function's mass is 6–8·10⁻¹³, against 3–10·10⁻¹⁴).
     It turns #49's `a₂` (c) from 2.5e-9 into 2.1e-5 [mm]. That is the same term, and the same direction, as the
     bit-exact excess.
   - It does **not** reproduce the excess in planet b's `a₄` and `a₅`. On #42 it gives 2.3e-7 and 6.1e-7, against
     the bit-exact 5.5e-7 and 1.2e-6 (float: 2.2e-7 and 3.5e-7).
5. **The bit-exact mirror also over-counts** (a defect of my tool, which errs conservative). `RunM.pin`, `add2` and
   `scaleq` add the output's node radii to masses that already contain them, and this compounds along the program.
   It is the likely source of the b excess in `a₄` and `a₅`. **Not verified.** A corrected bit-exact run (1.5–2 h
   per cell) would settle it.
6. **The weights are not a lever.** Summing the final majorant with the weights 1.007^|k| (`--weighted-rem`), instead
   of unweighted (the bound on real angles), raises `η` by only 8–19% (#42: c 1.13×, b 1.08×; #46: c 1.19×, b
   1.11×) [mm].

**So the float mirror is design A with negligible rounding**, and the bit-exact mirror is design A at P = 64 with
scalar radii, over-counted. The true P = 64 figure lies between the two. For `a₂` it is near the bit-exact one; for
b's `a₄` and `a₅` it is probably nearer the float one [e].

**Correction.** Earlier in this task I attributed the gap to the float mirror keeping reduce errors per mode
("`a₂` differs because the float mirror keeps reduce errors per mode"), and the tool's first docstring said
"validated". Item 2 refutes that attribution, and this paragraph replaces it.

**Options to make the rounding negligible** [e]:
- **Fold the bracket constants into the derivative models** before the products: scale `dU` and the ramps by
  `1/(f h_j)`, so the absolute rounding is not multiplied by up to 3·10⁴. This needs about 15 more digit bits of
  headroom.
- **Raise P to 96** (256-bit slots).
  - #49's window is 725 × 85 × 256 = 15.8 Mbit, under the 2²⁴-bit numeral cap.
  - P = 128 (288-bit slots, 17.7 Mbit) would break the cap at #49.
  - About +15–25% per product [e].
  - A P = 128 bit-exact run of the small box failed the default book's `boxOk` and `j_red_w` checks. A different
    P needs a re-derived book.
- **Per-mode rounding arrays** would remove only the 2K factor of the ramps, not the bracket constants.

### Caveats

- **The forward mode is emulated** (METHOD-SCOPE): about a factor 2 either way. A margin of 2 is about the
  emulation's own uncertainty.
- **χ₁'s Taylor tail per mode** uses the degree-4/degree-3 ratio, capped at 0.9. On every cell, 5,800–6,150 modes
  exceed 0.9, as on the per-slab cells. A certificate needs a rigorous per-mode tail there (kamx-hd11964's `χ*`
  lemma).
- **Memory.** The generator peaks at 7.7 GB max RSS under the 8 GB cap. Max RSS overstates the cgroup charge, and
  nothing was killed.

### Files (HD-SLAB45)

- `applications/hd11964/scripts/tf_order2float.py`: the float mirror (new). Its diagnostics are `--scalar-reduce`,
  `--weighted-rem`, `--f-mass=X` and `--round=P`; the defaults are unchanged by them.
- `docs/campaign/studies/HD-LAYER-PIECES/slab45/`:
  - `ff-c4*.json` and `ff-s*.json`: the 5 + 28 runs;
  - `ff-perslab-c*.json`: the 7 per-slab cells, in the float mirror;
  - `slab45-table.json`: the tables;
  - `subplan45.json`: the sub-cell plan;
  - `diag/`: `sr-*` (scalar reduce), `wr-*` (weighted), `fm-*` (f mass), `r64-*` (rounding), `k-*` (the small
    box), `mf-s22` (bit-exact);
  - `runs/`: the run scripts and the table script;
  - `inputs.sha256`: the charts and generators, which are under `~/kam-data/hd11964/hd-layer/` and not in git.
- **Reproducibility.** After the diagnostic flags were added, a default re-run of #43 gave terms identical to the
  chain's (`diag/repro-c43.json`).
