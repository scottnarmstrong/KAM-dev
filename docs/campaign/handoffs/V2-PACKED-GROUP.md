# V2-PACKED-GROUP handoff (kamx-packed): grouped block modules, and T″'s two chains rebuilt grouped

Task (orchestrator, 2 Nov, after V2-PACKED-FIXEDCOST):
- implement `--group=8`, Full by count and Low by memory with B71/B64 alone;
- rebuild T″ Full grouped, under 4 GB, as the A/B check against PROD-TPP's 2,149.4 CPU-s, and report;
- record the ruling in the design.

Follow-up (orchestrator): build T″ Low grouped too (12 modules, B64/B71 alone) as the matching check, if it fits
before 04:30. Start each process only while anon memory is below 18 GB, for the headroom of kamx-pk-gen's release
build. The grouping goes into the release package later, by owner decision.

**Ruling:** `Elab.async false` is a per-library option in the generated packages' Lake configuration (the
`leanOptions` of the chain library). It is never a `set_option` line in a module, and never in KAM-dev's core
library.

Branch **`v2-packed-group`**, from `v2-packed-fixedcost` `f8642fd5` (itself from `v2-packed-prod` `5ae03607`). The
branch changes tooling, receipts and docs only. No Lean file under `KAM/` changes, and no landed or generated root
changes. kamx-pk-gen's lg00-release build (worktree `lg00-release`) was not touched. This work runs in the packed
package `.lake/v2-packed-prod/pkg` of this worktree only.

## Result

- **T″'s Full chain, grouped, is one theorem again:** `LG00P.TPP.jetFullG_check` and `jetFullG_check_cert`.
  - It has 44 modules instead of 197: the book, 18 ledger parts, `Data`, 22 grouped block modules `G0..G21`,
    `Chain` and `ChainCert`.
  - All pass, with no memory kill and a largest charge of 3.39 GB (G21). The axioms are standard (`propext`,
    `Classical.choice`, `Quot.sound`).
- **The same chain as PROD-TPP's, text for text.** After the tag `G` and the module root are renamed away:
  - the book, the 18 ledger parts, `Data` and `ChainCert` are byte-identical to `LG00P.TPP.Jet.Full.*`;
  - all 175 block theorems are identical, and so is the chain theorem's body (only `Chain`'s imports differ);
  - the plan's 175 blocks are identical.
- **Raw total: 2,040.2 CPU-s against PROD-TPP's 2,149.4 (−5%).** But the machine was 1.4–1.5× slower than during
  PROD-TPP's build, by two controls:
  - the 22 modules besides the blocks cost 944.2 CPU-s against 628.9 (×1.50). These are the book, the ledger,
    `Data`, `Chain` and `_cert`, with the same text except `Chain`'s imports.
  - 24 of the ungrouped block modules, rebuilt now as copies, cost 288.2 CPU-s against PROD-TPP's 207.2 (×1.39).
- **Same-period A/B: the grouped modules cost 0.53× their singles.**
  - Three groups of eight blocks, built as one module each and as 24 singles, in one interleaved queue of three
    processes, two rounds in opposite orders.
  - Grouped 153.9 / 151.7 CPU-s; singles 287.9 / 288.5. That is 6.4–6.5 CPU-s saved per module removed.
  - Largest charge 3.32 GB grouped against 3.30 GB singles.
- **The whole Full chain, compared at the same speed: −33%.**
  - Today: ungrouped about 3,012 CPU-s (the blocks 1,096.1 / 0.53, plus the identical modules 944.2) against
    grouped 2,040.2.
  - At PROD-TPP's speed: 2,149.4 → about 1,435 CPU-s, with the blocks at 1,520.4 → about 806.
  - This is inside the FIXEDCOST projection for Full (153 modules removed × 4.0–5.3 = 612–811 CPU-s, 28–38%):
    714 CPU-s saved, 4.7 per module removed at PROD-TPP's speed, and 6.4 under today's load.
- **Wall time at three processes.** The block wave took 6.5 min (Data 02:19:28 → Chain 02:26:00) against PROD-TPP's
  9.6 min (22:11:04 → 22:20:43), on a slower machine.
- **T″'s Low chain, grouped, is one theorem too:** `LG00P.TPP.jetLowG_check` and `jetLowG_check_cert`.
  - It has 45 modules instead of 110. `--group=8 --group-alone=64,71` gives 12 block modules: 10 groups of up to 8,
    plus B64 and B71 alone.
  - All pass, with no memory kill. The largest charge is 3.83 GB, B71 alone (G10); PROD-TPP sampled that block at
    3.72 GB. The axioms are standard.
  - Its text is the built Low chain's after renaming, and the default options reproduce the built Low chain byte
    for byte (Checks).
- **Low, raw: 879.9 CPU-s against PROD-TPP's 1,789.3 (−51%).** This time the machine was faster:
  - the 33 modules besides the blocks cost 415.7 CPU-s against 677.5 (×0.61);
  - the 22 singles of the A/B cost 197.2 against PROD-TPP's 311.0 (×0.63).
- **Low, same-period A/B: 0.66×.**
  - Three groups (8–15, 40–47, 65–70; 22 blocks), interleaved, two rounds: grouped 129.8 / 131.5 CPU-s against
    singles 197.2 / 197.2. That is 3.5 CPU-s saved per module removed, on a quiet machine.
  - Charges: 3.35 GB grouped against 3.29 GB singles.
  - Low's blocks carry more kernel work each (14.4 CPU-s on average at PROD-TPP against Full's 8.7), so the fixed
    part is a smaller share.
- **The Low chain at equal speed: about −21%.** At PROD-TPP's speed, 1,789.3 → about 1,415 CPU-s, with the blocks
  at 1,111.9 → about 737. Today, ungrouped about 1,116 against grouped 879.9. The block wave took 3.0 min
  (Data 03:02:32 → Chain 03:05:34) against PROD-TPP's 7.5 min (21:48:31 → 21:56:04).
- **The whole torus (T″, Low + Full) at PROD-TPP's speed:** 3,938.7 → about 2,850 CPU-s (−28%, about 1,090 saved).
  FIXEDCOST projected 870–1,160 (22–29%).

## What was done

- **`scripts/packed/jet_prod_gen.py`** (the emitter) gains four options. The defaults reproduce the PROD emission.
  - **`--group=N`:** up to N consecutive block theorems per module `G<g>`, with the theorems unchanged. `Chain`
    imports the `G<g>`. The plan JSON records the groups.
  - **`--group-alone=i,j,…`:** each listed block gets a module of its own (Low: 64 and 71, whose single charges
    are 3.62 and 3.72 GB).
  - **`--tag=T`:** the chain's names are `<stage><T>`: `jbFullG`, `nFullG_*`, `kbFullG_i`, `blkFullG_i`,
    `jetFullG_check`. This includes the `inv`/`sqrt` candidates named in block literals, the P64 lesson.
  - **`--modroot=R`:** the chain's modules live under `R` (default: the prefix), the module root of the chain
    library.
- **`scripts/packed/prod_pkg_gen.py`** (new) writes the package's `lakefile.lean`.
  - The `LG00P` part is byte-identical to the hand-written PROD lakefile (`--check` reported `SAME` before the
    change).
  - `--chain-lib=LG00PG` adds the chain library `LG00PG` with `leanOptions := lg00pLeanOptions.push
    ⟨`Elab.async, false⟩`.
  - After the change, `lake build --no-build` of the four existing `ChainCert` targets (T′/T″ × Low/Full)
    reports "All targets up-to-date (3922 jobs)". The `LG00P` modules keep their builds.
  - Lake passes the option, as the setup files show (`setup_options.txt`): `Elab.async: false` for
    `LG00PG.…FullG.G0` and `…Led0`; only the core options for `LG00P.…Full.B0`.
- **`scripts/packed/run_par.sh`:** the block wave matches `B<i>` or `G<g>`.
- **`scripts/packed/prod_sum.py`:** the block class matches `B<i>` or `G<g>`.
- **`scripts/packed/group_pipe.sh [Full|Low]`:** T″'s grouped run of one chain (emit, build; resumable,
  DEADLINE 04:30).
- **`scripts/packed/group_ab_gen.py`, `group_ab.sh`, `group_ab_sum.py`** (`--stage=Low` / `STAGE=Low` for Low):
  the same-period A/B.
  - The probes are copies under `LG00P.FC.*` / `LG00PG.FC.*`, removed afterwards; `group_ab_gen.py` rewrites them.
- **`scripts/packed/group_emit_check.py`:** compares an emission with the built chain, text for text.
- **Design:** `docs/campaign/design/V2-PACKED.md` §12.14 records the fixed cost, the grouping and the ruling.

## Measured (receipts `docs/campaign/studies/V2-PACKED-GROUP/`)

T″ Full, by class. PROD-TPP is the ungrouped chain (1 Nov, 22:08–22:21 UTC); GROUP is grouped (2 Nov,
02:14–02:26 UTC). Both ran three processes at a time, each under 4G.

| class | PROD-TPP modules | CPU-s | GROUP modules | CPU-s | largest charge (GROUP) |
|---|---:|---:|---:|---:|---:|
| book | 1 | 3.4 | 1 | 6.7 | 0.65 GB |
| ledger parts | 18 | 608.9 | 18 | 912.9 | 1.46 GB |
| data | 1 | 6.8 | 1 | 10.0 | 0.92 GB |
| block theorems | 175 | 1,520.4 | 22 | 1,096.1 | 3.39 GB |
| chain | 1 | 6.2 | 1 | 9.1 | 0.98 GB |
| `_cert` | 1 | 3.6 | 1 | 5.5 | 0.47 GB |
| **total** | 197 | **2,149.4** | 44 | **2,040.2** | 3.39 GB |

The same-period A/B (`group_ab_summary.json`), CPU-s:

| round (order) | group 2 (16–23) | group 10 (80–87) | group 18 (144–151) | grouped | singles | ratio |
|---|---|---|---|---:|---:|---:|
| 1 (groups first) | 32.9 / 77.3 | 56.9 / 102.7 | 64.2 / 107.9 | 154.0 | 287.9 | 0.535 |
| 2 (reversed) | 31.2 / 77.4 | 56.6 / 101.2 | 63.9 / 110.0 | 151.7 | 288.5 | 0.526 |

Each cell is grouped / the eight singles. The grouped probes cost what the same groups cost in the chain build
(G2 33.3, G10 59.7, G18 65.0 CPU-s), so the A/B and the chain build ran under the same load.

The emission (Python, under the 8G cap) took 11 min 42 s for Full.

T″ Low, by class. PROD-TPP's Low ran 1 Nov, 21:43–21:56 UTC; the grouped Low ran 2 Nov, 03:00–03:06 UTC. Both
used three processes, each under 4G. The certificate copy (4 modules, 17.5 CPU-s) is shared and was not rebuilt.

| class | PROD-TPP modules | CPU-s | GROUP modules | CPU-s | largest charge (GROUP) |
|---|---:|---:|---:|---:|---:|
| book | 1 | 4.7 | 1 | 2.8 | 0.45 GB |
| ledger parts | 29 | 647.1 | 29 | 393.1 | 1.01 GB |
| data | 1 | 12.2 | 1 | 8.6 | 0.82 GB |
| block theorems | 77 | 1,111.9 | 12 | 464.3 | 3.83 GB |
| chain | 1 | 9.8 | 1 | 8.0 | 1.18 GB |
| `_cert` | 1 | 3.7 | 1 | 3.2 | 0.45 GB |
| **total** | 110 | **1,789.3** | 45 | **879.9** | 3.83 GB |

The Low same-period A/B (`group_ab_low_summary.json`), CPU-s, grouped / singles:

| round (order) | group 1 (8–15) | group 5 (40–47) | group 9 (65–70) | grouped | singles | ratio |
|---|---|---|---|---:|---:|---:|
| 1 (groups first) | 35.5 / 60.9 | 46.0 / 70.3 | 48.3 / 66.0 | 129.8 | 197.2 | 0.658 |
| 2 (reversed) | 35.8 / 60.1 | 46.4 / 71.6 | 49.3 / 65.6 | 131.5 | 197.2 | 0.667 |

The grouped probes cost about what the same groups cost in the chain build: G1 39.8, G5 47.0, G9 49.4 CPU-s.

## Checks

- **Grouped Full build.** 44 modules, all `exit 0`, no OOM kill; the largest charge was 3.39 GB.
- **Grouped Low build.** 45 modules, all `exit 0`, no OOM kill; the largest charge was 3.83 GB (B71 alone).
  - Before it was built, the emitted `LG00PG.TPP.Jet.LowG` matched the built Low chain text for text, in the
    package itself (`emit_check_lowG_pkg.json`).
- **Text identity with PROD-TPP's chain** (Result). Checked with Python on the package, after renaming
  `LG00PG.TPP.Jet.FullG` → `LG00P.TPP.Jet.Full` and `FullG` → `Full`.
- **Axioms** (`audit/axiomsG.out`):
  - `jetFullG_check`, `jetFullG_check_cert`, `blkFullG_0` and `blkFullG_174` depend on `[propext, Classical.choice,
    Quot.sound]`;
  - `#print axioms` was run by `lean` on a scratch file (`audit/AxiomsG.lean.txt`).
  - Likewise `jetLowG_check`, `jetLowG_check_cert`, `blkLowG_0` and `blkLowG_76` (`audit/axiomsLowG.out`).
- **The existing builds are intact:** `lake build --no-build` of the four `ChainCert` targets after the lakefile
  change: up to date.
- **Low, by emission into a scratch directory** (not built; `emit_check_low_default.json`, `emit_check_lowG.json`,
  by `group_emit_check.py`):
  - **default options:** all 110 files are byte-identical to the built T″ Low chain, and so are the module list and
    the plan. The emitter's defaults reproduce PROD.
  - **`--group=8 --group-alone=64,71 --tag=G --modroot=LG00PG`:**
    - the plan's 77 blocks are identical;
    - after renaming, the book, the 29 ledger parts, `Data` and `ChainCert` are byte-identical, and all 77 block
      theorems and the chain body are identical;
    - 12 block modules: 0–7, 8–15, 16–23, 24–31, 32–39, 40–47, 48–55, 56–63, 64 alone, 65–70, 71 alone, 72–76
      (`TPPLowGPlan.json`, `modules_TPP_LowG.txt`).
- **Full, re-emitted with the final emitter** into a scratch directory: all 44 module files, the module list and
  the plan are byte-identical to the built grouped chain (`emit_check_fullG_reemit.txt`). The committed emitter
  reproduces what was built. (The emitter's wording for one-block modules was settled after the build. Full has
  none: its groups hold 7–8 blocks.)
- **Lint and line lengths:**
  - `scripts/lint_sources.sh` gives the same result as at PROD-FIX: `check_lean_modules: PASS`, `FROZEN-ANCHOR
    GUARD OK`, and the old ABI-step failure (a frozen `.olean` is not built in this worktree). The branch changes no
    Lean file: `git diff v2-packed-prod -- KAM` is empty.
  - The generated modules are not under `KAM/`, so the lint does not read them. Some docstring lines exceed 100
    characters: the template's source line (as in PROD) and the new `G<g>` summary line.

## Uncertainties

- **Load.** The comparisons with PROD-TPP's figures are confounded by the machine's load: ×1.39–1.50 slower for
  Full, ×0.61–0.63 for Low. The same-period A/Bs are the clean measure, and −33% and −21% apply their ratios to the
  whole chains.
- **The saving per module removed depends on the load:** 6.4 CPU-s (busy, Full's A/B), 3.5 (quiet, Low's A/B) and
  4.0–5.3 in FIXEDCOST.
- **B71 alone** reached 3.83 GB, 0.46 GB below the 4 GiB cap. It was 3.72 GB at PROD-TPP, sampled every 0.2 s.

## Errata and deviations

- **Errata:** none. No pinned source was read.
- **Deviations:** none. Every build went through `run_gated.sh` or `fc_meas.sh` (4G scope, anon gate).

## Next

- **The release package adopts the grouping later, by owner decision** (it re-emits the chains):
  - the chain library with `Elab.async false` (`prod_pkg_gen.py --chain-lib=…`);
  - `--group=8` for Full and `--group=8 --group-alone=64,71` for Low.
  - At PROD-TPP's speed, a grouped Full chain costs about 1,435 CPU-s and a grouped Low chain about 1,415.
- **T′'s Low.** Its PROD receipts have one block above 3.5 GB: B71 at 3.76 GB, with B64 next at 3.46 GB.
  `--group-alone=64,71` covers T′ as well.
- The consumers' theorems (`jetFull_check_cert` …) keep their statements under the new names (`jetFullG_…`). A
  consumer switching to the grouped chain changes only the imported module and the name.

## Resume after reboot (lemma.farm reboots at 05:00 UTC Mon 2 Nov; /tmp is wiped)

**State at 03:11 UTC (2 Nov).**
- Done and committed on `v2-packed-group`: T″'s grouped Full and Low chains built, both same-period A/Bs, and the
  emission checks.
- No process of mine is running, and nothing needs rerunning.
- The built grouped chain is in the package (`.lake/v2-packed-prod/pkg/LG00PG/…` and its `.lake/build`), under
  `/home`, so it survives the reboot. The package's `lakefile.lean` now has the `LG00PG` library
  (`prod_pkg_gen.py --chain-lib=LG00PG --check` verifies it).

Commands (from the worktree root, branch `v2-packed-group`):
```
# the grouped T'' chains: emit (if the module list is missing; Full about 12 min, Low about 3.5) and build;
# resumable
DEADLINE= nohup bash scripts/packed/group_pipe.sh Full > .lake/v2-packed-prod/tpp/group_pipe.log 2>&1 &
DEADLINE= nohup bash scripts/packed/group_pipe.sh Low > .lake/v2-packed-prod/tpp/group_pipe_low.log 2>&1 &
# the same-period A/Bs (about 6 min each at J = 3), their summaries, and the removal of their probes
DEADLINE= bash scripts/packed/group_ab.sh
DEADLINE= STAGE=Low bash scripts/packed/group_ab.sh
python3 -I scripts/packed/group_ab_sum.py .lake/v2-packed-prod/logs/group_ab_r1 .lake/v2-packed-prod/logs/group_ab_r2
python3 -I scripts/packed/group_ab_sum.py --stage=Low .lake/v2-packed-prod/logs/group_ab_low_r1 \
  .lake/v2-packed-prod/logs/group_ab_low_r2
python3 -I scripts/packed/group_ab_gen.py .lake/v2-packed-prod/pkg --remove
# the receipts by class
python3 -I scripts/packed/prod_sum.py docs/campaign/studies/V2-PACKED-GROUP/modules_TPP_FullG.txt \
  .lake/v2-packed-prod/logs/group_full
python3 -I scripts/packed/prod_sum.py docs/campaign/studies/V2-PACKED-GROUP/modules_TPP_LowG.txt \
  .lake/v2-packed-prod/logs/group_low
```
