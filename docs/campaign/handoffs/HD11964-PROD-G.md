# Handoff HD11964-PROD-G (phase 2: the reduced-mass observable in the high-precision producer)

Worker kamx-hd11964, branch `hd11964-prodg` (from `main` at `9a2b6a4e`). Python only, no Lean. Nothing pushed.

**Task** (orchestrator, 2 November 2026). Make the rigorous order-2 producer support the reduced-mass observable G,
the reduced Delaunay action of the landed `ObservableBridge`/`ReducedElements` at `ν' = redMass ν μ`.
- Per cell, the range of `F − G` at ≥ 128 bits.
- On the 50-cell fitted cover, at `R(d + ε)` with `ε = 2.73e-4`, `d = 1.727e-3`.
- Matching kamx-redmass's float figures (`scripts/cover2_obs.py`, `validation/cover2-obs-k0.2-d2e-3.json`, margin
  18.3), so that DESIGN A's cells can certify the `F − G` form.
- The data format to be coordinated with kamx-hd-layer through the orchestrator.

**Status: DONE.** All 50 cells ran (exit 0). The high-precision margin is **18.30** against the float 18.32
(see Results). The data format still awaits kamx-hd-layer's answer. The METHOD-SCOPE note is at the end.

## What was built

`applications/hd11964/scripts/prod2_hp.py --obs`. It is additive: the generator output (`chi1`, `chi2`, `T1_l1`,
`T2_l1`) is unchanged, and the block `obs` is added.

1. **`G_i − Λ_i`.**
   - Computed from the chart jets the producer already has (LP's chart, mpmath at `PREC = 256` bits), with the frozen
     definitions at `ν' = ν/√(1 + μν)`:
     `E' = |p|²/(2ν') − ν'/|q|`, `a' = −ν'/(2E')`, `G = ν'√a'` (`keplerEnergy`, `keplerAxis`, `keplerAction`).
   - On planet `i`'s angle grid, as jets of degree `DJ = 4` in its three cell variables.
   - Rounded to `2^-184`; exact 1-D DFT with integer twiddles at `2^-216`, one rounding.
   - Checks:
     - `keplerAction ν (chart) − Λ` vanishes: every coefficient is ≤ 1e-76;
     - at `u = 0`, the closed form `Λ(1/√((1 + k)(1 − k(2a/r − 1))) − 1)`, `k = μν`
       (`keplerAction_redMass_eq_div_sqrt`), agrees to ≤ 1e-76.
2. **`F_i − Λ_i = D_i χ₁ + D_i χ₂ − ½{D_i χ₁, χ₁}`** (the Lean `approxIntegral₂ (castAdd i) χ₁ χ₂`,
   `prod2.Prod2.run2`). On the grid to degree `DJ − 1 = 3`:
   - `D_i χ₁` comes from the main pass;
   - the second angle derivatives `∂_{λ_j} D_i χ₁` take three extra exact inverse DFTs;
   - the bracket is the Lean `pb` on the jets, with the cell frame's symplectic `(u_r, u_t)` as for `G₂`;
   - `D_i χ₂` takes one inverse DFT;
   - then one exact forward DFT.
3. **`F_i − G_i`**, as the coefficient-wise difference: `G_i − Λ_i` sits at the modes `(k_c, 0)` (planet c) or
   `(0, k_b)` (planet b).
4. **The ranges.** The form is `cover2_obs`'s (`cover2.summary`): `[c₀ − s, c₀ + s]`, `s = ℓ¹(degree ≤ 3) − |c₀| + rem`.
   - All exact integers at `2^-184`; `|c|` is rounded up and the bounds outward. They are stored at `2^-160`.
   - The remainder `rem` is the producer's estimate: `2 ×` the degree-4 `ℓ¹` for `G − Λ`, and the geometric
     continuation beyond degree 3 for `F − Λ` and `F − G`.

`scripts/prodg_summary.py` compares the outputs with `cover2_obs.py`'s float records
(`~/kam-data/hd11964/cover2/obs-k0.2-d2e-3.jsonl`) and recomputes the margins.

## Results (all measured)

Command, per cell `K = 0..49`, serially under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`:
`python3 -I scripts/prod2_hp.py --plan=validation/cover2-plan-k0.2-d2e-3.json --cell=K --obs --out=obs-cK.json.gz`.
Outputs are in `~/kam-data/hd11964/prodg/` (815 MB, 10.7–13.4 MB per cell; not committed). The summary is
`validation/prodg-obs-summary.json` (committed), from
`python3 -I scripts/prodg_summary.py --dir=~/kam-data/hd11964/prodg --float=~/kam-data/hd11964/cover2/obs-k0.2-d2e-3.jsonl`.

**Ranges over the cover** (the union over the 50 cells, at `R(d + ε)`, rounded outward):

| planet | `F − Λ` | `G − Λ` | `F − G` | float `F − G` (`cover2_obs`) |
|---|---|---|---|---|
| c | ±3.113e-5 | ±7.386e-6 | [−2.43957e-5, 2.43986e-5] | contained in the HP range |
| b | [−1.6742e-4, 1.6779e-4] | [−1.6543e-4, 1.6592e-4] | [−4.57614e-5, 4.56489e-5] | contained in the HP range |

**Agreement with the float figures:**
- In every cell and for both planets, the HP `F − G` range contains the float one. Its width is 1.00008–1.0019 ×
  the float width.
- The largest deviation of a bound, relative to the float width, is 9.7e-4 (c, cell 7) for `F − G` and 8.0e-6 for
  `G − Λ`.
- That deviation comes from the remainder estimate only. At `DJ = 4` the HP `F − Λ` has Taylor degree 3 and uses the
  geometric continuation, while the float run has degree 4 and uses `2 ×` the degree-4 `ℓ¹`. With the float
  remainder substituted, the HP bounds agree to ≤ 6.8e-6 of the width in every cell (`dev_rel_same_rem_max`). So the
  exact parts `ℓ¹` and `c₀` match the float run.
- The exact plan's slightly enlarged `h` (≤ 3.5e-5 relative) is inside these figures.

**Margins** (the float `η` of `cover2_obs`, `T` = 10³ yr = 6741.897):
- `margin_bound_obs = d_obs / max_p (η_p T + width(F_p − G_p)) = 18.304`, against the float 18.318.
- The baseline form `F − Λ` at `d = 2e-3` gives 5.915 (float 5.917).
- The smallest per-cell margin is 18.43 (cells 43 and 44), then 18.68 (cells 38 and 39).

**Checks** (every cell, both planets):
- `keplerAction ν (chart) − Λ` vanishes to ≤ 1.04e-76;
- the closed form at `u = 0` agrees to ≤ 1.11e-76.

**Cost:**
- 22 508 s wall in total (6.25 h), 251–1376 s per cell. The slowest is cell 46 (368 × 80).
- Peak anon is 3.8–7.0 GB per cell under the 8 GB cap; the highest is 7.03 GB on cell 48 (496 × 64).
- Grids: 36 cells at 256 × 80, 6 at 288 × 80, 4 at 368 × 80, 3 at 496 × 64, 1 at 544 × 64.
- The runner set `OMP_NUM_THREADS=2`; the work is Python integers, so BLAS threads hardly matter. It waited before
  each cell until the user's total RssAnon was below 13 GB (the 20 GB gate).

**What is and is not rigorous.**
- Exact: the integer DFTs, the coefficients, `ℓ¹`, `c₀`, and the outward rounding.
- Not rigorous: `rem` is the producer's estimate, the same kind as `cover2_obs`'s. The layer's certified remainder
  (`tfBoundOk`) replaces it.
- Not rigorous: the margins use the float `η`. The certified `η` is the layer's (forward mode), and the METHOD-SCOPE
  note shows it does not fit the 10³-yr budget on the current cover.
- So these ranges are the targets `[lo_i, hi_i]` the layer certifies against, not certificates themselves.

## Data format (proposal for kamx-hd-layer, through the orchestrator)

One gzipped JSON per cell: `obs-cK.json.gz`, where `K` is the index of `HD11964.CoverPlan.fitPlan`'s distinct cells
(`prod2_hp.plan_cells`). Its contents:
- the existing generator format: `cell` (exact rationals `c`, `h`, `a`, `b`, the cell map), `S`, `chi1`, `chi2`,
  `FB`, `OUTB`, `grid`, `DJ`;
- the block `obs`:
  - `nu_red` (50 digits) and the definitions of `G`, `F` and the range;
  - `planets.{c,b}.FmL`, `.GmL`, `.FmG`: `lo`, `hi` (integers at `2^-OUTB`, rounded outward), `scale`, and the float
    readings `lo_float`, `hi_float`, `c0`, `l1`, `rem`, `rem_kind`, `deg_l1`;
  - `planets.{c,b}.GmL_coef`: the Taylor × Fourier coefficients of `G_i − Λ_i` in planet `i`'s three cell variables
    (`u_Lam_i` and `u_xi_c, u_eta_c` or `u_r, u_t`) and its own angle. They are stored as
    `{"e0,e1,e2": {"k": [re, im]}}` at `2^-OUTB`, `k ≥ 0`, with `G − Λ = Σ_m u^m Σ_k c[m][k] e^{ikλ_i}` plus the
    conjugate for `k > 0`. Degree 4.
  - `planets.{c,b}.checks`.

**What the layer needs in order to certify `lo_i ≤ F_i − G_i ≤ hi_i` on a cell:**
- its `F − Λ` model, already planned (§3 of `HD-LAYER-interface.md`: `D_kχ₁ + D_kχ₂ − ½{D_kχ₁, χ₁}`);
- a model of `G_i − Λ_i`, in one of two ways:
  - built from its chart leaves `q`, `p` at `ν'`: products, then `(q·q)^{-1/2}`, `1/E'` and `√a'` with its
    existing `sqrt`/`inv` witnesses;
  - or pinned from `GmL_coef`, with a remainder it certifies.
- `tfBoundOk` on the difference, with the target `[lo_i, hi_i]`.

**Questions for the layer:**
- Does it also want `F − G`'s degree ≤ 3 coefficients pinned? They cover modes up to `(2K_c, 2K_b)`; about 0.5 MB
  per cell per planet.
- Does it want `G − Λ` to Taylor degree 5? That is cheap (the chart jets are 1-D in the angle); only `F − Λ`'s
  degree is tied to `DJ`.

## METHOD-SCOPE (owner request, 2 November ~16:00 UTC): certification routes for the 10³-yr theorem

Scope only: no Lean was built. One float mirror was run: `scripts/secular_rate.py`, under the 8 GB cap with
`OMP_NUM_THREADS=1`. Labels: **[m]** measured, **[m2]** measured on the layer's two mirrored cells (#28, #49),
**[e]** estimated.

### Facts

- **The budget is pinned.**
  - `η_i T + (hi_i − lo_i) < d`, with `d + ε ≤ r/2`.
  - LP-LIFT's threshold fixes `r ≤ δ/12`, `δ = Λlo_c − C̄`, so `r = 1/250` (`Threshold.lean`). `d` cannot grow.
  - At `T = 10³` yr (`T = 6742`) this gives `η < 2.7e-7`, or `2.4e-7` after the `F − G` width (about `9e-5`).
- **True rates** [m]. The float term-by-term `ℓ¹` over all 50 cells (`cover2-obs`):
  - `η_c` grows from `1.0e-10` (slab 0) to `2.0e-9` (slab 6), about 20×;
  - `η_b` is flat, `1.8e-10 – 4.4e-10`;
  - so the true rate is 135× or more under the budget.
- **Certified rates** [m2]. Design A gives `1e-4 – 3e-3`; forward mode gives `9e-8 – 7e-7`.
  - The loss factor of forward mode (certified/float) is about **350 for planet c** on both cells, and **600–1200
    for planet b**.
  - Applied per slab [e]: c goes from `3.6e-8` (slab 0) to `6.9e-7` (slab 6), so it fails at 10³ yr from about
    slab 4. b is `1.1e-7 – 5.3e-7`, i.e. **0.4–2× the budget in every slab**.
- **The eccentricities barely move in 10³ yr** [m]. `secular_rate.py` computes `{Γ_i, ⟨P⟩}`, the first-order secular
  exchange that no fast-angle normal form removes.
  - Its maximum over `Δϖ` is `8e-11` at the nominal state, `≤ 2.2e-10` in the 1σ box and `≤ 9.8e-10` on the whole
    region.
  - That is `ΔΓ_c ≤ 6.6e-6`, i.e. `Δe ≤ 1.3e-4`, over 10³ yr.
  - Check: `{Γ_c + Γ_b, ⟨P⟩} = 4e-17`, as secular AMD conservation requires.
- **The region does not match the observations.**
  - Observed: `e_c = 0.106 +0.088/−0.071` and `e_b = 0.101 ± 0.045`. The AMD `Ĉ = 0.0095` is 96 % in planet b.
  - `R(d)` is defined by the total AMD (`C̄ = 1.06 Ĉ`). So it contains `e_c` up to 0.66 (all of b's AMD moved into
    c). That is unreachable in 10³ yr (`Δe ~ 1e-4`), yet it is the whole c-corner (#46–49).
  - It also **excludes most of the 1σ box**: `e_b > 0.105` at any `e_c`, and `e_c = 0.19` with nominal `e_b`
    (AMD 0.0102 > `C̄`).

### Which bounds are intrinsically loose

1. **Remainders against cancellation (the main loss).**
   - Each bracket term of `{F_i, H}` is a small difference of large products.
   - A model remainder of relative size `ε` (0.4–1.2 % at degree 3 on these cells [m2]) does not cancel. So
     certified ≈ `ε κ` × true, with `κ = ` (product size)/(true size) ~ `10⁴–10⁵` [e]. That is the ×350–1200.
   - Inside the method the only lever is `ε ∝ (h/R)^{D+1}`: higher degree or smaller cells.
2. **Planet b's `κ` comes from the heliocentric splitting** [e].
   - `P = μ f` contains the monopole and indirect parts, of size `μ ν_c ν_b / a_b` (order `α⁰`). They cancel in
     the true rate but not in the remainders.
   - In Jacobi coordinates they are absorbed into b's Kepler problem: the perturbation is `O(μ α²)`, with
     `α = a_c/a_b = 0.073` and `α² = 5e-3`.
3. **Planet c at high `e_c`** [m].
   - The λ_c-modes decay slowly: the strip is `ρ_c ≈ 0.025` at `e_c = 0.66` (HOLO).
   - Their Taylor radius in the slow variables shrinks like `1/k`, so the per-mode remainders reach about 1 beyond
     `k ≈ 80` on #49 [m2].
   - This is a property of the AMD-defined region, not of the system.
4. **Slow-direction Cauchy on remainders** (design A): ×10³–10⁴. Forward mode removes it [m2].
5. **Minor.** The triangle inequality over the five terms (×4) and `ℓ¹` against sup (×1.5–3) affect only the
   polynomial parts.

### The candidates

| # | route | removes | statement | Lean (est.) | kernel (est.) | risk | verdict |
|---|---|---|---|---:|---:|---|---|
| 1 | refine #46–49 only (`h_ξc, h_ηc ∝ 1/K`) | loss 3 | none | ≈ 0 here (plan data) | +≈100 cells × 50–150 CPU-h | b unaffected | insufficient alone: b is at the budget everywhere |
| 2 | smaller region | loss 3 | (2a) smaller `C̄`: impossible, `C̄ = 1.06 Ĉ` and the nominal AMD alone reaches `e_c = 0.65`. (2b) per-planet `e` bounds = row 7 | — | — | — | see 7 |
| 3 | order-3 normal form + forward mode | the intrinsic `μ²` rate, already ≥ 135× under the budget | none | +≈1500 (χ₃, deeper identity) | more brackets | high | not recommended: one more bracket level propagates `ε κ` deeper |
| 4 | grid + certified Lipschitz / second derivatives | the polynomial models | none | ≈ 1000 | `n⁶` points × certified point evaluations | high | not recommended: derivative bounds of the rate carry the same `κ`; 6 slow dimensions |
| 5 | validated integration (10⁴ orbits), or a hybrid | everything, in principle | none | ≥ 5–10k (no validated-ODE layer) | Kepler shear: initial angles spread after ≈ 3 yr [e], so ≥ 10³–10⁴ boxes × 5e5 Taylor-model steps | very high | not recommended; the hybrid gains nothing (the drift argument already covers every `T ≤ d/η`) |
| **6** | **`T = 10²` yr**, forward mode, current cover | the budget gap | 10² yr | layer ≈ 2500–3000 (its estimate); **here none** (`DriftData.T` is data) | 50 × 50–150 CPU-h = **2.5k–7.5k CPU-h** | low–moderate | **recommended first** (see below) |
| 7 | **secular confinement**: an approximate integral `F^Γ_c = Γ_c + {Γ_c, χ₁}` | loss 3; and it fixes the statement | per-planet `e` ranges (RV 1σ or 2σ box), still 10³ yr | ≈ 1000–1500 | slabs 0–1 (≈25 cells); b still needs row 1's halving for b (×4) → 5k–15k CPU-h | moderate | the route to 10³ yr, with b refined |
| 8 | Jacobi chart | loss 2: b's `κ` falls by about `α⁻² ≈ 200` [e] | none | ≥ 2000–3000 (new chart, Hamiltonian identity, lift, observable bridge) | as row 6 | high | research option |

**Row 7 in detail** (my angle).
- **The identity.** `{Γ_c, h} = 0` (`h` depends on `Λ` only), so `chartRate_approxIntegral₂` generalises from the
  action `Λ_i` to `Γ_c`.
  - The new first-order rate is the secular term `{Γ_c, ⟨P⟩}` (the `k = 0` mode is not in `S`). It is
    `≤ 2.2e-10` [m] in the 1σ box.
  - With `δΓ_c = 1e-3` the Γ budget is `1.5e-7`: 700× the secular rate, room for the ×350 loss.
- **One integral suffices.** `Γ_b = AMD − Γ_c`, and AMD is controlled by `L` and the Λ-drift.
- **The region** becomes `Λ` in the box ± `d` plus per-planet `Γ` ranges. `e_c ≤ 0.19 + δ` gives slabs 0–1.
- **Lean.** The generalised identity (≈ 400–600), the bridge with three integrals (≈ 200), the region and cover with
  Γ bounds (≈ 400). LP-LIFT's `δ` with `C̄ ≈ 0.02` gives `r ≈ 3.2e-3`, `d ≈ 1.6e-3`: the budget falls by 20 %.
- **It does not fix b.** At 10³ yr the b-loss needs halved b-cells (an estimated /4–/8 on b's remainder parts) or
  row 8.

### Recommendation: row 6

**The step:** a first certified rung at `T = 10²` yr with forward-mode slow derivatives, on the current 50-cell cover,
in the `F − G` observable form.
- **Why.** It is the only route with measured headroom: the budget is `2.4e-6`, against at most `6.9e-7` (c) and
  `5.3e-7` (b) per slab [e], i.e. a margin of ≥ 3.5× (c, slab 6) and ≥ 4.6× (b).
- **It wastes nothing.** Every 10³-yr route needs the same forward-mode layer.
- **No Lean on this side.**
- **Check first.** Run the layer's mirror `tf_order2m.py --fwd-slow` on one cell per slab (7 cells), to replace the
  per-slab extrapolation.

**Then 10³ yr by row 7 plus refined b-cells.** Decide after two mirrors: one halved b-cell (b's loss factor) and the
`Γ_c` rate on a slab-0 cell.

**The statement change in row 7 is the owner's call.** The RV-box hypothesis is arguably the better theorem: the
present AMD-defined neighbourhood leaves out most of the 1σ box.

**The `F − G` producer (PROD-G, above)** is needed by every route. Its 50-cell run continues in the background,
within the caps.
