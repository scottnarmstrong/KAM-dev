# HD-LAYER receipts (kamx-hd-layer, 1–2 November 2026)

The measured cell slice of `docs/campaign/handoffs/HD-LAYER.md`. Every probe was run alone, under a 4 GiB cgroup
cap, by `scripts/packed_tf/run_probe.sh`: `LEAN_NUM_THREADS=1`, `nice -n 5`, `/usr/bin/time`, the cgroup charge
sampled every 0.2 s. The probes themselves are generated and not committed; `tf_slice.py` regenerates them.

| file | content |
|---|---|
| `costs-full.csv` | One row per probe of the slice's plan (412). Columns: the form that passed (generated, or `B` = the balanced-table form, `Fast.lean`, after an OOM kill of the generated form), CPU, kernel, peak, first-run OOM. From `summarize.py`. |
| `summary-full.json`, `summary-full.txt` | The per-kind totals and the generated-versus-balanced comparison on the same probes (the rows are `costs-full.csv`). |
| `receipts.csv` | Every raw receipt, one row per run. Sets: `full_log` (generated form), `retryB_log` (balanced-table re-runs), `split_log`, `fastB_log` (balanced copies and merged probes), `p64B_log` (`P = 64`), `c80B_log` (the interior cell, `K_c = 80`), `diag_log` (weight tables, ramps), `small_log` (the small test cell). |
| `plan-summary-*.json` | Each producer run's summary: book, radii, `η`, producer seconds. `full` = the worst cell, `P = 128`; `p64`; `c80` = the interior cell; `small` = the `e_c = 0.1`, `K = 16 × 6` test cell. |
| `extrapolation.json` | `extrapolate.py`'s fit and the *estimated* per-cell and cover figures. |
| `axioms.txt` | `#print axioms` of the main results. |
| `inputs.sha256` | SHA-256 of the generator inputs: the HD 11964 data, the cell files, the scripts at the measured commit. |
