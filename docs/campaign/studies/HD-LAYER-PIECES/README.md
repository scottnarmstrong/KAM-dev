# HD-LAYER-PIECES receipts (kamx-hd-layer, 2 November 2026)

The 2-cell rehearsal of `docs/campaign/handoffs/HD-LAYER-PIECES.md`.

**The cells.** #49 (slab 6, the worst cell) and #28 (slab 2, the 60° wedge) of the fitted cover
(`cover2-plan-k0.2-d2e-3.json` on `hd11964-p2`).

**How the receipts were made.**
- P = 64; one Lean process at a time.
- Each module or probe in its own process, under the 4 GiB cap (`scripts/packed_tf/capped.sh`).
- The cap was `systemd-run` (`mode systemd`) when the user manager was up. From 11:26 to about 12:05 UTC it was the
  anonymous-RSS watchdog (`mode watchdog`).

| file | content |
|---|---|
| `production-c28-receipts.csv`, `production-c49-receipts.csv` | One row per module of the cell's production tree (`production.py` + `build_prod.sh`): book, data, probes, assembly. Wall, CPU, max RSS, the cap mode, the sampled peak (cgroup or anonymous RSS), kills, exit. |
| `production-c28-summary.json`, `production-c49-summary.json` | The trees: η of the pair function, probes, theorems, modules, generation seconds. |
| `costs-c28.json`, `costs-c49.json` | `prod_costs.py`: per-kind totals, the coefficient-probe fit, and the order-2 per-cell estimate (labelled *estimated*). |
| `order2-c28.json`, `order2-c49.json` | `tf_order2.py`, with the producer's input remainders: `a₁`–`a₅`, `η`, `sup |F − Λ|`, remainders, block counts, seconds. |
| `order2z-c28.json`, `order2z-c49.json` | The same with exact inputs (`--zero-rem`): the blocks' own radii only. |
| `block-probes.csv` | The closed-form ramp probes (`RampM_*`: the small box and #49's box) and the order-2 block probes (`O2c28_*`, `O2c49_*`: `tfDThOk`, `tfTailOk`, their one-ulp attacks, the literal-load base). |
| `axioms.txt` | `#print axioms` of the main results and of the two production theorems. |
| `inputs.sha256` | The chart and generator data of the two cells and the plan. The data are under `~/kam-data/hd11964/hd-layer/`, not in git. |

## `slab45/` (HD-SLAB45, 3 November 2026)

Slabs 4–5 of the fitted cover at T = 10² yr, in the `F − G` form: the 7 cells as they are, and their 28 sub-cells
with planet b's `(u_r, u_t)` halved. All runs are the float mirror `tf_order2float.py --fwd-slow`, unless noted.
Every run was under `systemd-run` with an 8 GB cap and `OMP_NUM_THREADS=1`, one at a time. The handoff section is
HD-SLAB45 in `docs/campaign/handoffs/HD-LAYER-A.md`.

| file | content |
|---|---|
| `ff-c43.json` … `ff-c48.json`, `ff-s0.json` … `ff-s27.json` | One run per cell or sub-cell: the terms `a₁`–`a₅`, `η` and `F − Λ` per planet; the inputs' sizes; the seconds. Cells #42 and #46 are `ff-perslab-c42/c46.json`. |
| `ff-perslab-c{0,16,28,36,42,46,49}.json` | The float mirror on the per-slab cells of METHOD-SCOPE. |
| `slab45-table.json` | The margins against 2.7e-6 and 2.4e-6, per cell and sub-cell, and the worst sub-cell per parent (`runs/tab45.py`). |
| `subplan45.json` | The sub-cell plan: the centres and half-widths of the 28 sub-cells, with parent and `(σ_r, σ_t)`. |
| `diag/sr-*.json` | `--scalar-reduce` on every cell and on #49. |
| `diag/wr-c42.json`, `diag/wr-c46.json` | `--weighted-rem`. |
| `diag/fm-c*.json` | `--f-mass` on #0, #36, #42, #46, #49. |
| `diag/r64-c*.json` | `--round=64` on #42, #46, #49. |
| `diag/k-*.json` | The small box (#42, chart box 40 × 10): float, float with the f mass matched, bit-exact P = 64 (`tf_order2m.py`). |
| `diag/mf-s22.json` | The bit-exact mirror (`tf_order2m.py --fwd-slow`, P = 64) on sub-cell s22. |
| `diag/repro-c43.json` | #43 re-run with the defaults after the diagnostic flags were added: terms identical to `ff-c43.json`. |
| `runs/` | The run scripts (they reference the session's scratchpad paths) and the table script. |
| `inputs.sha256` | The charts and generators. The data are under `~/kam-data/hd11964/hd-layer/`, not in git. |
