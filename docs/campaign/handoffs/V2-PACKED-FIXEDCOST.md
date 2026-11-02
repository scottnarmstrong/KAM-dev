# V2-PACKED-FIXEDCOST handoff (kamx-packed): the per-process fixed cost of the packed chain modules

Task (orchestrator, 2 Nov, after the P = 64 verdict): measure what a block module's fixed cost is (import and olean
loading of the closure, environment setup, elaboration of the data literals), and test three levers:
- narrower imports for the block modules;
- fewer, larger blocks where memory allows;
- a lighter shared data module.

A/B on a few T″ Full blocks, one Lean process at a time under 4 GB, and report the projected whole-torus saving.

Branch **`v2-packed-fixedcost`**, from `v2-packed-prod` `5ae03607` (PROD-FIX). It adds tooling and receipts only:
no Lean file under `KAM/` and no landed or generated file changes. The probes are scratch modules of the packed
package (`.lake/v2-packed-prod/pkg/LG00P/FC/`). They are copies of built T″ block theorems under new module
names, and were removed after the study. `scripts/packed/fc_probe_gen.py` rewrites all 45 of them byte for byte
(`--check` verified it before the removal).

## Answer

- **The fixed part of a block module is 4.0 to 5.3 CPU-s per process**, not about 20. It is 4.0 when the machine
  is quiet and 5.3 under the load the builds run in.
  - Over T″ Full's blocks that is 46–61% of the class: 175 × (4.0 … 5.3) of 1,520.4 CPU-s.
  - It is 28–37% of an average T″ Low block module (14.4 CPU-s).
- **Where it goes:**
  - **Lake's own work for each `lake build <Module>`: 2.4–3.5 CPU-s.** Of that, about 1.0 CPU-s comes from the
    chain's ledger sources in the closure: `Data` and its 18 ledger parts, 219 MB of source text.
  - **Lean's import of the closure: 1.0–1.6 s**, plus page faults and initialization. The process costs 1.3–2.0
    CPU-s before the first theorem.
  - **Not significant:**
    - the elaboration of the block's statement (6 ms: the data are constants of `Data`, so a block elaborates no
      literal);
    - the ledger lookups in the kernel: 0.2 s for the last of 706 keys, 0.12 s for B100's 13 keys.
- **The lever that works: several block theorems per module.** The statements and theorem names stay the same,
  and the elaboration must be sequential (`Elab.async false`). It saves 5.3–5.6 CPU-s per module removed (median of
  the rounds under load; 4.0 in the quiet round). The charge stays at the largest single block's: Full 3.08 vs 3.11 GB and 3.42 vs 3.46 GB.
- **Narrower imports and a lighter data module** gain at most 0.15 CPU-s (Lean) plus 1.0 CPU-s (Lake) per module.
  Merging pays both once per merged module, without a statement change.
- **Projected saving: 870–1,160 CPU-s per torus (22–29%) with up to 8 blocks per module.** On T″, Low + Full go
  from 3,956 to about 2,800–3,080 CPU-s. T′ has the same module counts, so both tori save about 1,750–2,300 CPU-s.
  The derivation is under Projection.

## Measured (receipts `docs/campaign/studies/V2-PACKED-FIXEDCOST/`)

All runs are one process at a time under `MemoryMax=4G` (`scripts/packed/fc_meas.sh`, the cost capture of
`run_module.sh`). CPU is user + sys. Charges are the cgroup's, sampled every 0.2 s.

The machine is shared: the load average was 12–13 on 16 cores from other sessions. Single timings drift about
10–30% between periods, so the A/B was repeated with the two sides interleaved (`fc_repeat.sh`).

### What one block module costs (T″ Full)

| run | CPU-s | of which |
|---|---:|---|
| `lake build` of B100's copy (quiet, 01:13 UTC) | 9.13 | |
| `lean` alone on the same file (`-Dprofiler=true`) | 6.77 | import 1.02 s; kernel ("type checking") 5.37 s; elaboration 6 ms; interpretation 0.19 s |
| so Lake's own share | 2.36 | |
| `lake build` of B49's copy (`texp`, the cheapest kind) | 4.36 | `lean` alone 2.15 |
| an empty module with a block's imports (`lean`) | 1.30 quiet; 1.97 loaded | import 1.0 s quiet; 1.6 s loaded |
| `lake build` no-op of a built block | 2.5 quiet; 3.4 loaded | |

Kernel lookups (`decide +kernel` probes on `jdFull.L`, 706 keys): the last key costs 0.20 s, and B100's 13 keys
0.12 s.

### The import closure and Lake (median of 3, under load)

| closure | `lean`, empty module: CPU-s (import s) | `lake build` no-op, CPU-s |
|---|---:|---:|
| nothing (`Init`) | 0.24 (0.20) | |
| the jet stack's base `Packed.JetNode` | 1.82 (1.48) | 2.49 |
| `Packed.JetStage` | 1.83 (1.47) | |
| `Packed.JetCheck` (all jet-stage definitions) | 1.84 (1.54) | 2.49 |
| + the jet literal `LG00P.Jet` and the certificate copy | | 2.45 |
| a block's imports (+ `Full.Data` and its 18 ledger parts) | 1.97 (1.62) | 3.49 |

- The Lean import cost is the KAM certificate and Mathlib closure under `JetNode`. Every block needs it for the
  definitions that `ok` unfolds. The jet stages, the jet literal, the certificate copy and the ledger add only
  0.15 CPU-s together.
  - The ledger oleans are 614 MB, but they are mapped lazily. An empty module that imports all of them has a
    charge of 0.29 GB.
- Lake's no-op cost rises by 1.0 CPU-s when the 219 MB of ledger source is in the closure. The job count barely
  changes (3,301 → 3,321), so the cost is most likely the per-invocation hashing of those sources. This is
  inferred, not traced.

### Lever: several block theorems per module

Probe modules: copies of T″'s blocks, each theorem unchanged (`decide +kernel` on `kb<C>_i.toT …`), in one module
with `set_option Elab.async false`. All runs below exited 0, with no memory kill.

| set | rounds | singles, CPU-s (median) | merged, CPU-s (median) | saved per module removed (rounds) | largest single charge | merged charge |
|---|---:|---:|---:|---|---:|---:|
| Full B100–B107 (8 `seg`) | 4 | 89.0 | 50.2 | 5.3 (4.0, 5.2, 5.4, 5.7) | 3.11 GB | 3.08 GB |
| Full B108–B129 (22 mixed) | 3 | 239.6 | 121.1 | 5.6 (5.9, 5.6, 5.3) | 3.46 GB | 3.42 GB |
| Low B71, B64, B70, B57 (the four largest charges) | 1 | 63.9 | 47.8 | 5.4 | 3.71 GB | 3.84 GB |

- **The merged module's kernel time is about the sum of the singles'.** For B100–B107 by `lean` alone, the merged
  run spends 34.3 s in the kernel against 36.7 s for the singles together. The saving is the per-process part.
- **The charge does not grow on Full** (both sets above). On Low's four heaviest blocks it grows by 0.13 GB, to
  3.84 GB, which is 0.45 GB below the cap. Low's groups must be formed by charge (Projection).
- **Lean's default asynchronous elaboration does not fit.** With 8 theorems in a module and `LEAN_NUM_THREADS=1`,
  the next theorem's kernel check runs beside the previous one. The module (`M8`, the control) was killed at the
  4 GB cap: after 16.0 CPU-s under `lake build` and 14.0 under `lean`. With `Elab.async false` the same theorems
  ran one after another, with a charge of 2.89–3.08 GB.
  - **This needs a ruling.** It is not a heartbeat, recursion-depth or synthesis override, but it would be a
    `set_option` line in every generated block module.
  - The alternative is a per-library `leanOptions := #[⟨`Elab.async, false⟩]` for the block modules, in a new
    `lean_lib`. Changing the options of the existing `LG00P` library would most likely retrace, and so rebuild,
    every `LG00P` module. That is untested.

### Levers that do not pay

- **Narrower imports** (only the jet-stage modules a block needs). All block kinds need the definitions up to
  `JetStage`, and `JetCheck` adds 0.01 CPU-s to that. The floor is `JetNode`'s closure (1.82 CPU-s), which is
  landed code.
- **A lighter shared data module.** Dropping the ledger from a block's closure would save about 0.15 CPU-s in Lean
  and 1.0 CPU-s in Lake per block module. It needs a per-block sub-ledger in the statement and a lemma that its
  lookups agree with the chain's ledger. Merging recovers the same cost without a statement change: it is paid
  once per merged module.
- **Larger blocks** (more heavy steps per theorem). Not tested. The block charges are already near the cap: up to
  3.46 GB at Full (`--heavy=8`) and 3.72 GB at Low (`--heavy=34`). The kernel cost is not fixed, so the gain
  would only be fewer ledger nodes at the block boundaries.

## Projection (whole torus, T″ as built in PROD-TPP: Low 1,806.8 + Full 2,149.4 = 3,956.2 CPU-s)

The saving is the number of block processes removed × the fixed cost per process: 4.0 CPU-s (quiet) to 5.3 (the
median under load, where the builds run). Block statements, names, the ledger and the chain theorem are unchanged.
`Chain` imports the grouped modules instead of `B<i>`.

| grouping | Full modules | Low modules | processes removed | saved, CPU-s | of T″ |
|---|---:|---:|---:|---:|---:|
| up to 8 blocks per module | 22 | 12 | 218 | 872–1,155 | 22–29% |
| up to 22 blocks per module | 8 | 6 | 238 | 952–1,261 | 24–32% |

- **Low's groups.** Low's grouping keeps B71 and B64 alone, because their single charges are 3.72 and 3.62 GB.
  The other 75 Low blocks, at most 3.37 GB each, go in groups of up to 8 (or 22).
- **After grouping:** T″'s block classes go from 2,632 to 1,480–1,760 CPU-s. The torus goes from 3,956 to
  2,800–3,080 CPU-s, and at 3 processes its block wave from about 15 to 8–10 minutes.
- **T′.** It has the same module counts (77 Low and 175 Full blocks), so the saving is about the same. Both tori
  together save about 1,750–2,300 CPU-s.
- **Up to 8 blocks per module is the recommended grouping.** It gets about 92% of the m = 22 saving, a failed
  theorem costs at most one 8-block module, and 34 block modules keep 3 processes busy.
- **Further, untested:**
  - **The ledger parts** (47 per torus, at most 1.37 GB each) could be halved by doubling `--led-nodes`: 23 × 4.0–5.3
    = 90–120 CPU-s more, if their charge stays under the cap.
  - **One Lake process per chain** instead of one per module would remove most of the remaining 89 Lake starts:
    2.5–3.5 CPU-s each, 220–310 CPU-s. Lake 4.35 has no per-process memory cap and no job limit, so this needs a
    memory-capped `lean` wrapper.

## Files

- `scripts/packed/fc_meas.sh`: one capped command with its costs (the anon gate of `run_gated.sh`).
- `scripts/packed/fc_probe_gen.py`: the 45 probe modules (`--check` compares them with the files on disk).
- `scripts/packed/fc_merge_ab.sh`: the first A/B pass.
- `scripts/packed/fc_repeat.sh`: the interleaved repeats.
- `scripts/packed/fc_imports.sh`: the import closures and Lake no-ops.
- `scripts/packed/fc_sum.py`: the summary (`fc_summary.json`), rounded once at the end.
- `docs/campaign/studies/V2-PACKED-FIXEDCOST/`:
  - `runs/`: every run's `.cost` and `.out`, and the driver logs;
  - `runs/COMMANDS.txt`: the command of each run;
  - `probes/`: representative probe modules, and the hand-written first-pass probes (`scratch_*`), as `.lean.txt`;
  - `fc_summary.json`;
  - `inputs.sha256`: the 35 copied block modules of the package.

## Checks

- Every probe build exited 0 with no memory kill, except two:
  - the asynchronous control `M8`, killed at 4G as described;
  - the lookup probe `e4_L_b100`. Its proposition was false: not every exponent is 128. The kernel evaluated it
    in 0.12 s, and that time is the lookups' (`runs/COMMANDS.txt`).
- The merged modules contain the copied theorems unchanged. `fc_probe_gen.py --check` matched all 45 probe files
  before they were removed.
- The probes ran one at a time, each started only while the user's anon memory was below 18 GB. The largest
  charge was 3.84 GB (`L4s`).
- `scripts/lint_sources.sh` gives the same result as at PROD-FIX: `check_lean_modules: PASS (4174 Lean files)`,
  `FROZEN-ANCHOR GUARD OK`, and the old ABI-step failure (a frozen `.olean` is not built in this worktree). The
  branch changes no Lean file: `git diff v2-packed-prod -- KAM` is empty.
- No build of a landed or generated module; no `lake clean`. The package's own modules were not rebuilt: the
  probes are new module names, and the T″ chains' outputs are untouched.

## Uncertainties

- **Load.** The fixed cost depends on the machine's load: 4.0 CPU-s quiet, 5.3–5.6 under load. The projection
  gives both ends.
- **Low's grouping** was tested on one set (the four heaviest blocks). The other groups' charges are projected
  from the singles' receipts, plus the small growth seen.
- **Lake's ledger cost** is attributed to source hashing by elimination (the job count barely changes). It was not
  traced.

## Errata and deviations

- **Errata:** none. No pinned source was read for this study.
- **Deviation (minor):** the three import-only probes of the `e9_` runs (`LG00P.FC.Imp.I_check`, `I_cert`,
  `I_all`; `example : True` and imports only) were each first built once by a plain `lake build`. That was outside
  `fc_meas.sh`, so without the 4G scope and `nice`. Their measured no-ops ran in the scope. Each charge is about
  0.3 GB (the `e8_` runs of the same files).

## Next

- If the grouping is wanted: `jet_prod_gen.py --group=8` would emit `B<g>` modules of up to 8 block theorems,
  with groups formed by charge (any block whose single charge is above 3.5 GB stays alone). It needs a ruling on
  `Elab.async false`: in the source, or per library.
  - Validation: re-emit T″ Full under a new tag, build it, and compare it with PROD-TPP's 2,149.4 CPU-s.
  - Nothing of this is implemented.
- The design note (`V2-PACKED.md` §12) gets a paragraph if the grouping is adopted.

## Resume after reboot (lemma.farm reboots at 05:00 UTC Mon 2 Nov; /tmp is wiped)

**State at 02:00 UTC (2 Nov).**
- The study is done and committed on `v2-packed-fixedcost`. No process of mine is running, and nothing needs
  rerunning after the reboot.
- The probe modules were removed from the package. The receipts are committed.

To repeat the measurement (from the worktree root; about 30 minutes, one process at a time under 4G):
```
python3 -I scripts/packed/fc_probe_gen.py .lake/v2-packed-prod/pkg            # write the 45 probe modules
bash scripts/packed/fc_merge_ab.sh > .lake/v2-packed-prod/logs/fc/ab_driver.log 2>&1
(bash scripts/packed/fc_imports.sh; bash scripts/packed/fc_repeat.sh) > .lake/v2-packed-prod/logs/fc/repeat_driver.log 2>&1
python3 -I scripts/packed/fc_sum.py .lake/v2-packed-prod/logs/fc fc_summary.json
```
The first probes are not in these drivers: the direct `lean` runs (`e2_`–`e6_`), the lookup probes (`e4_`), the
closure no-ops (`e9_`) and the Low set (`e10_`). They are single `fc_meas.sh` calls, listed with their commands in
`docs/campaign/studies/V2-PACKED-FIXEDCOST/runs/COMMANDS.txt`. The hand-written first-pass probes are in `probes/`
as `scratch_*.lean.txt`.
