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
