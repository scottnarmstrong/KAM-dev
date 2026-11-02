# MAG-PACKED-GATE handoff: the magnetic barrier torus by the packed route (one-torus gate)

Brief: `/home/scott/kam-tools/briefs/MAG-PACKED-GATE.md` (2026-11-02). Worker kamx-pk-cons; branch `mag-packed` from
`origin/main` `747ef8e4b` (local, not pushed). Input: the MAG packed-gate package `certificates/magnetic/` at
`origin/mag-pilot` `0098a031`, copied read-only to `~/kam-data/mag-packed/data/`.

## Result (2026-11-02, 16:30 UTC): the gate passes

**`MagP.mag_certifiedTorus` is kernel-checked, with standard axioms only.**
- The statement (`.lake/mag-packed/pkg/MagP/PK/Main.lean`):
  `∀ {ωstar : Fin 2 → ℝ}, FreqEncloses 2 MagP.Data.base.freqBox ωstar →`
  `IsDiophantine ↑MagP.Data.base.params.γ ↑MagP.Data.base.params.tau ωstar → CertifiedTorus MagP.Data.base ωstar`.
- The hypotheses are those of the core's `checkV2With_sound`, on either route.
- The proof is `checkV2With_jetBaseLPackedJL_sound … pk_checkJ hω hdio`. The certifier's run `pk_checkJ` is
  `checkV2With_jetBaseLPackedJL_of pkBaseJ pkEngineJ`, from the base check and the refined engine test, each
  assembled from per-part kernel decisions.
- `#print axioms MagP.mag_certifiedTorus`: `[propext, Classical.choice, Quot.sound]`
  (`docs/campaign/studies/MAG-PACKED-GATE/build/axioms.txt`).
- `MagP.Data.base` is MAG's certificate as MAG's own emitter writes it (`mag_sofx_lean.py` from mag-pilot
  `0098a031`, on the JSON whose SHA256SUMS pass). There are three changes, all mechanical (§3 below):
  - the names: `KAM.Magnetic.Data.Mag.` becomes `MagP.Data.`, in module names and the namespace;
  - one import path: mag-pilot's `KAM.Magnetic.Support.Format` becomes main's `KAM.Magnetic.Data.Format`, which is
    the same text;
  - **an added `open KAM.Magnetic KAM.Magnetic.Data` line** (`open KAM.Magnetic` in `Witness.lean`). It restores
    the names that MAG's nested namespace `KAM.Magnetic.Data.Mag` resolves on its own.
- AUDIT-MAG-PACKED-GATE-1 reran MAG's emitter and found exactly these changes. It also checked in the kernel, against
  `mag_cert.json`, every field the statement reads, so the added `open` line changes no meaning there.
- The theorem at MAG's own constant `KAM.Magnetic.Data.Mag.base` is `MagB.mag_certifiedTorus_mag`, with standard
  axioms. It is built in a third scratch package over MAG's data under MAG's own names (section "For MAG", item 3).
- The witness is `MagP.refinedWitP`: MAG's Hamiltonian claims and packed-bound frame claims (finding B). It is
  untrusted input, and `CertifiedTorus` does not mention it.

**The build.**
- The package has 807 modules (`.lake/mag-packed/pkg`, opt-in, on no branch's library). The last harness pass
  (`run-main6`) gives "806 passed, 0 failed": every module in `MagP.PK.Main`'s closure.
- The 807th is `MagP.Data.Witness`, MAG's own witness module. MAG's emitter writes it and it is counted in the
  package and the cost, but it is outside the theorem's closure.
- 26 modules ran under the 8 GB exception, by the orchestrator's ruling of 2 Nov, about 15:05 UTC (below). All
  others ran at the 4 GB cap, at most 2 at a time, and only while user anon memory was below 18 GB.

**The 8 GB exceptions** follow the orchestrator's ruling of 2 Nov, about 15:05 UTC: "the oversized modules may run
with an 8 GB cap (MemoryMax=8G, MemorySwapMax=0), strictly ONE such process at a time, started only while user anon
memory < 12 GB, with no other Lean process of yours running alongside it". Each ran alone (`--jobs 1`), was started
only while user anon memory was below 12 GB, and had no other Lean process of mine beside it. The receipts are in
`build/exceptions_8G.tsv`, with ledgers
`ledger_exc.tsv` and `ledger_exc2.tsv`. CPU is user + sys; the peak is the cgroup's charged peak.

| modules | count | charged peak (GB) | CPU-s each |
|---|---:|---:|---:|
| Gram defect entries `Gram.Dn{0,1}_{0,1}` | 4 | 6.38–6.48 | 28.4–31.3 |
| torsion stage DG entries `TorsJ.StDG_{0_1,1_0}` | 2 | 5.34–5.35 | 23.4–23.7 |
| torsion stage DN entries `TorsJ.StDN_{0,2,3}_{0,1}` | 6 | 5.38–5.53 | 34.5–42.6 |
| torsion stage XN entries `TorsJ.StXN_{0,2,3}_{0,1}` | 6 | 4.47–4.78 | 29.0–31.3 |
| torsion averages `TorsJ.T_{0,1}_{0,1}` | 4 | 4.45–4.61 | 27.6–30.1 |
| frame sup norms `FramesJ.T_{0,1}_{0,1}` | 4 | 4.76–5.00 | 27.7–28.2 |
| **total** | **26** | **max 6.48** | **811 CPU-s** |

No exception module was OOM-killed (`oom_kill 0` in every receipt).

**Cost against MAG's projection.**
- **MAG's 30–130 CPU-h is a pre-freeze PROJECTION, not a measurement.** It is from mag-pilot
  `docs/explorations/mag/FREEZE-PROPOSAL.md`: "certificate emission and kernel check" on the landed route, at
  CertFixed 160–192 with about 1.7–2.3k keys. MAG has built no Lean data. The certificate actually issued is
  CertFixed 128 with 2,407 keys.
- **The packed figures below are measured Lean CPU only.** They exclude:
  - the Python generation (mirrors and emitters). The timed runs total about 0.3 h wall (Low mirror 489 s, Full
    mirror 267 s, torsion mirror 114 s, Full chain emitter 76 s), and the data emitter, the Low chain emitter, the
    witness and `mag_pk_gen` were not timed;
  - the 0.30 CPU-h of failed attempts (below).
- They are measured over all ten run ledgers: the last passing row per module, current modules only
  (`build/cost.txt`, `build/cost.json`, `scripts/packed/mag_cost.py`).

| stage | modules | CPU-s | CPU-h | peak GB |
|---|---:|---:|---:|---:|
| MAG's data: advice books (never evaluated by the packed route) | 134 + 9 est. | 6,219 + ≈ 418 est. | 1.84 | 1.03 |
| MAG's data: embedding, witnesses, certificate | 24 + 1 est. | 104 + ≈ 5 est. | 0.03 | 0.57 |
| MAG's landed checks (static, Hamiltonian bounds and claim, embedding, `refinedCore`) | 13 | 156 | 0.04 | 2.20 |
| jet literal and bridge | 1 + 1 est. | 5 + ≈ 5 est. | 0.00 | 1.02 |
| Low chain (ledger 87, blocks 156, book/data/chain 4) | 247 | 3,412 | 0.95 | 3.81 |
| Full chain (ledger 51, blocks 91, book/data/chain 4) | 146 | 1,562 | 0.43 | 4.23 |
| packed data (memos, books, fronts) | 108 | 469 | 0.13 | 1.34 |
| packed Gram | 19 | 323 | 0.09 | 6.48 |
| packed torsion on the jet | 82 | 1,793 | 0.50 | 5.53 |
| packed frames, invariance, energy | 17 | 235 | 0.07 | 5.00 |
| route witness, assembly and statement | 4 + 1 est. | 31 + ≈ 5 est. | 0.01 | 0.51 |
| **all, one torus** | **807** | **≈ 14,750** | **≈ 4.1** | **6.48** |
| **the packed route proper** (without MAG's data and landed checks) | 624 | 7,829 | **2.17** | 6.48 |

- **About 7–32× below MAG's projection all-in, and 14–60× for the packed route proper.** This compares a
  measurement with an estimate made under other parameters (above). MAG's data, 1.9 CPU-h, is paid by either
  route.
- **Estimates.** 12 modules have no passing ledger row, because their receipts were overwritten by a later reuse
  check: 9 advice books, `MagP.Data.Witness`, `MagP.Jet` and `MagP.WitnessP`. The last three were built by hand
  for the bridge and the witness. `MagP.Data.Witness` is outside the theorem's closure but counted here. They are
  estimated at the measured mean of the advice books (46.4 s) and at
  about 5 s for each small module.
  - AUDIT-MAG-PACKED-GATE-2 replayed the 11 of them in the theorem's closure from source at the 4 GB cap, all exit
    0: `MagP.Jet` 2.4 CPU-s, `MagP.WitnessP` 1.9 CPU-s, and the 9 advice books 33–90 CPU-s each (2.04–2.18 GB
    maxrss). The books took 556 CPU-s against the estimated 418, on a loaded machine: about +0.04 CPU-h in all.
- **Fixed cost.** About 4–6 CPU-s of each module is the process's import load (e.g. `PK.Main`: 8.2 s in all). So
  roughly 1 CPU-h of the 4.1 is per-process fixed cost, which grouping (`Elab.async false` chain libraries, as
  ruled for LG00) would cut.
- **Not in the table, being one-off or overhead:**
  - the core build of this worktree (the new Packed files and 23 snapshot gaps): 79 CPU-s
    (`build/ledger_core.tsv`);
  - failed attempts during development: 74 receipts, 47 of them OOM kills at 4 GB, 1,088 CPU-s (0.30 CPU-h).

**New core (all new files, under `KAM/CertificateSharp/Packed/`, standard axioms):**
- `Shift/{Base,Node,Chain,Cons,Tors}.lean`: the shift spellings with their `…S_eq` lemmas, and the per-part
  assembly lemmas;
- `JetLift.lean`, `JetConsLift.lean`: the lifted constant slots and the consumers that use them;
- `CheckParts.lean`: `checkEmbedding_of`;
- `JetConsLiftOf.lean`: `checkV2With_jetBaseLPackedJL_of`. Proving the run by `show … ; rw; rfl` hit "maximum
  recursion depth"; there was no override, and a generic lemma replaces it;
- 1,933 lines in all, every file under 1,500 lines and every line within 100 characters. No existing `KAM/**.lean`
  file is edited. `KAM/Root/CertificateSharp.lean` was regenerated by `scripts/gen_root_imports.py`.

**Checks.**
- `scripts/lint_sources.sh`: "OK" and "FROZEN-ANCHOR GUARD OK".
- Its ABI-hash step then stops on a missing olean of this worktree's seeded snapshot,
  `KAM.Frozen.Magnetic.Defs.MagAlpha`. 172 of the 316 frozen modules (Magnetic, SpinOrbit, Wave, the top-level
  theorems, …) have no olean here. It is not caused by this branch: `git diff 747ef8e4b -- KAM/Frozen manifest` is
  empty.
- The core modules were built serially (`~/kam-data/mag-packed/corebuild/build.sh`, "ALL-OK").
- The package was built by `scripts/packed/mag_run.py`, ending "DONE: 806 passed, 0 failed []".

**Deviations and open points.**
1. **Line caps in the generated scratch package.** The package uses LG00's chain-ledger format, and it is outside
   the sources and unlinted, like LG00's chain package.
   - Of its 138 ledger modules (`MagP.Jet.{Low,Full}.Led*`), 137 have 7,352–61,684 lines, with packed hex literal
     lines of up to 270 characters. The landed LG00 chains in the release clone are the same:
     `LG00Chains/TP/Jet/Full/Led14.lean`
     is 125,750 lines.
   - 286 other generated lines exceed 100 characters (corrected by AUDIT-MAG-PACKED-GATE-2):
     - 271 of them are at most 126 characters: LG00's block and chain templates with MAG's longer names;
     - 15 are longer, up to 2,305 characters: list literals in `MagP/Jet/Low/Data.lean` (6, up to 2,305) and
       `MagP/Jet/Full/Data.lean` (4, up to 1,189), and `Chain.lean` lines up to 129.
     - So the generator fix must split the literals too, not only wrap the templates.
   - Landing this package in a repository needs the same ruling as LG00's chains (V2-PACKED owner question 1).
     Otherwise the ledger literals must be split across about 3,000 more modules, at about 5 CPU-s of fixed cost
     each.
2. **The witness.** It is `refinedWitP` (packed frame claims), not MAG's `refinedWit` (finding B). A packed corner
   bound in the core would accept MAG's own witness.
3. **Rule breach, reported earlier.** At one point 3 Lean processes ran at once. After that, the data runner was
   held at 1 job while compiling.
4. **Errata.** None in MAG's pinned sources. Invariance on the packed route is 50× below err (finding C); this is
   not a defect.

**Reproduce:**
- the generators, in this order:
  - `scripts/packed/mag_data_emit.py`;
  - `mag_jet_extract.py`, then `mag_jet.py` and `mag_prod_gen.py` for Low and Full;
  - `mag_tors.py`, `mag_witness_packed.py`, then `mag_pk_gen.py`;
  - their inputs are in `~/kam-data/mag-packed/{data,jet,witness}`;
- then `python3 -I scripts/packed/mag_run.py LOGDIR 4G MagP.PK.Main --pkg .lake/mag-packed/pkg --jobs 2
  --anon-gb 18`, with the 26 exception modules first at `8G --jobs 1 --anon-gb 12`
  (`~/kam-data/mag-packed/exc_targets.txt` and the four `FramesJ.T_*`).

**Follow-up (ruled, after the gate): option 2.** Done: the section below.

## Option 2 (2026-11-02, 19:13 UTC): truncated memos, a small box, no 8 GB exceptions

**`MagP.mag_certifiedTorusT` is kernel-checked, with standard axioms only.** Same statement as the gate's theorem:
- `∀ {ωstar : Fin 2 → ℝ}, FreqEncloses 2 MagP.Data.base.freqBox ωstar →`
  `IsDiophantine ↑MagP.Data.base.params.γ ↑MagP.Data.base.params.tau ωstar → CertifiedTorus MagP.Data.base ωstar`;
- `#print axioms MagP.mag_certifiedTorusT`, and `MagP.pk_checkJT`: `[propext, Classical.choice, Quot.sound]`
  (`docs/campaign/studies/MAG-PACKED-GATE/opt2/axioms.txt`).
- The proof is `checkV2With_jetBaseLTPackedJLT_sound … pk_checkJT hω hdio`, from the new core (below).
- The same certificate `MagP.Data.base` and the same witness `MagP.refinedWitP` as the gate. So the bridge of "For
  MAG", item 3 applies to it unchanged, with `MagP.mag_certifiedTorusT` in place of `MagP.mag_certifiedTorus`.

**The route.** Gram, torsion, frames and the Low chain run on a small box, 43×25, instead of the data box 111×65.
The invariance and the energy keep the exact full-box memo and the Full chain.
- **Gram:** the boundary `DK` memo is checked against the landed model truncated to the box. `jBoxTrunc` drops the
  terms without a slot on the box into the radius, at `supNormUp`. The inverse witness is the certificate's
  `gramInv` truncated to the same box. Any witness is sound, because the Gram check certifies its own defect.
- **Torsion:** the same for the `D²K` memo. The nodes are rounded on the box, and the Low chain is on the box.
- **Frames:** the gate's frame tests on the box's torsion.
- **Invariance:** the exact full-box `DK` memo. The invariance rows are at most 1.5e-23 against `err` = 7.3e-22,
  while the truncated memo's radii reach 1.1e-9 (`opt2/mirror_43x25.txt`), so a truncated memo cannot pass.
  So it uses the gate's entries `pkGramE_*` (`pgEntries`, without the Gram products), the gate's guard and rows, and
  the gate's Full chain.
- Each window is 17,473 slots, against the gate's 116,145. The torsion width equals the jet's width (384).

**New core** (`69df7f827`; all new files, `KAM/CertificateSharp/Packed/Trunc/`, 1,098 lines, every line within 100
characters, standard axioms):
- `Gram.lean`: `dkModelT`, `pgEntryOkT`, `gramPackedCheckT`, and its soundness. The proofs are the landed ones, on
  the truncated models.
- `Tors.lean`: `ptD2OkT` and `ptD2AllT`, with the truncated `D²K` enclosures.
- `Route.lean`: the checks, `jetBaseLT`, `routeARefinedPackedJLT`, `checkV2With_jetBaseLTPackedJLT_sound`, and the
  `_of` lemmas that assemble the parts.
- No existing `KAM/**.lean` file is edited. `KAM/Root/CertificateSharp.lean` is regenerated.

**Mirrors** (Python, `mag_tors_t.py`; `opt2/mirror_*.txt`):

| box | Gram δ (truncated; full memo 8.3e-12) | `eps` | torsion margin | frames | verdict |
|---|---:|---:|---:|---|---|
| 34×20 | 2.3e-6 | 5.7e-6 | 0.219 | `sup |T|` 3.91343 > claim 3.912 | fails |
| **43×25** | **1.2e-7** | **3.0e-7** | **0.226** | L 2.47813, N 1.73786, Nt 2.87429, T 3.91184 | **passes** |

- At 43×25 every frame edge is under the gate's claims (`bL` 2.479, `bN` 1.738, `bNt` 2.875, `bT` 3.912), so the
  gate's witness is kept. The closest is `T`: 3.91184 against 3.912.
- 5,144 `DK` terms are dropped into the radii.

**The package** (`.lake/mag-packed/pkg2`, «kam-magt», opt-in; it requires the core and the gate's package, read
only):
- It has 186 modules (`MagT.*`), generated by:
  - `mag_prod_gen.py` (`MAG_ROOT=MagT MAG_TAG=T`): the Low chain on the box, 68 modules;
  - `mag_pk_gen_t.py`: the packed stages, 118 modules.
  - Declarations are in the namespace `MagP`, with names suffixed `T`.
- The theorem's closure has 531 modules: 345 from the gate's package and these 186. It is listed in
  `opt2/closure_MagT.PK.Main.txt`.
  - From the gate: MAG's data (167), the landed checks (13), the jet, its bridge and the witness (3), the Full chain
    (146), the full-box memo, books and Gram entries (16).
  - Not taken from the gate: the Low chain (247), the Gram core and defect entries, the torsion, the frames, and the
    gate's front module. That module defines both fronts, so it imports the gate's Low ledger. Option 2 re-emits the
    gate's guard, rows, Full chain check and energy, with `T` names, over a front with the Full chain only.
- **Build:** `mag_run.py … MagT.PK.Main --pkg .lake/mag-packed/pkg2 --jobs 2 --anon-gb 18`, 4 GB cap, in three runs:
  - `run-opt2`, 18:44–19:04 UTC: "142 passed, 9 failed". Whole-stage `TorsJ.StDN` and `TorsJ.StXN` (14,693 node
    terms each) were OOM-killed at 4 GB (`oom_kill 1`, `opt2/oom_whole_stage.txt`), and their 7 dependants were
    skipped.
  - The generator now splits those two stages entry by entry, as the gate does (`stageOkS` per entry,
    `stageAllS_of`). In the same regeneration, the invariance and energy moved off the gate's 8 GB Gram modules and
    its Low ledger (above).
  - `run-opt2b`, 19:08–19:13 UTC: "DONE: 178 passed, 0 failed []", with no other module built inside a module's
    build.
  - `run-opt2c`, 19:31–19:34 UTC, after splitting `TorsJ.StN` by entry too (the orchestrator's call, for headroom;
    it had passed whole at 3.76 GB, 88 % of the cap): 16 modules rebuilt, "DONE: 186 passed, 0 failed []". The
    axioms were checked again after it.
  - Ledgers: `opt2/ledger_opt2.tsv`, `opt2/ledger_opt2b.tsv`, `opt2/ledger_opt2c.tsv`.

**No 8 GB exceptions.**
- Every module of the closure was built at the 4 GB cap.
- The largest charged peaks are 4.23 GB (3.94 GiB), the gate's Full chain block, and 3.29 GB among option 2's own
  modules (`TorsJ.StDGi`).
- The split stage entries peak at 1.43–1.83 GB (N) and 1.35–2.25 GB (DN, XN).
- `mag_cost_t.py` lists every module of the closure built above the 4 GB cap or charged above 4 GiB: none.
- **Headroom (AUDIT-MAG-PACKED-GATE-2).**
  - The peaks are sampled from the scope's `memory.current` every 0.2 s, since kernel 5.15 has no `memory.peak`.
    So they are lower bounds, and the operative evidence is `oom_kill 0` in every receipt.
  - Five of the gate's Full chain blocks, which option 2 keeps unchanged, charged 95–98.5 % of the 4 GiB cap: `B4`
    4.228 GB (98.45 %), `B15` 4.220, `B16` 4.162, `B18` 4.086, `B17` 4.083. Four more charged 93–95 % (`B5`, `B19`,
    `B6`, `B7`). The audit counted four above 95 %; `B17` is at 95.07 %.
  - They passed, but they have less headroom than any option 2 module. If the cap or the data grow, splitting the
    Full chain into smaller blocks (the block size of LG00's chain generator) is the remedy.

**Cost: one torus, Lean CPU, by import closure** (`scripts/packed/mag_cost_t.py`; `opt2/cost_t.txt`, `cost_t.json`).
- It is the last passing row per module, over the gate's ten ledgers and option 2's three.
- 11 gate modules with no passing row are estimated as in "Result": 9 advice books at their measured mean of
  46.4 s, `MagP.Jet` and `MagP.WitnessP` at 5 s each. AUDIT-MAG-PACKED-GATE-2 replayed all 11 at the 4 GB cap,
  exit 0. The books measured 556 CPU-s against the estimated 418, on a loaded machine: about +0.04 CPU-h.

| stage | gate: modules | gate: CPU-s | option 2: modules | option 2: CPU-s |
|---|---:|---:|---:|---:|
| MAG's data (advice books, other) | 167 | 6,741 | 167 (shared) | 6,741 |
| MAG's landed checks | 13 | 156 | 13 (shared) | 156 |
| jet literal, bridge, route witness | 3 | 15 | 3 (shared) | 15 |
| Low chain | 247 (111×65) | 3,412 | 68 (43×25) | 594 |
| Full chain | 146 | 1,562 | 146 (shared) | 1,562 |
| packed data and fronts | 108 | 469 | 8 shared + 48 | 357 |
| Gram | 19 | 322 | 8 shared + 9 | 395 |
| torsion | 82 | 1,793 | 44 | 838 |
| frames | 8 | 143 | 4 | 38 |
| invariance, energy | 9 | 93 | 9 | 80 |
| assembly and statement | 4 | 31 | 4 | 24 |
| **all, one torus** | **806** | **14,735 (4.09 CPU-h)** | **531** | **10,799 (3.00 CPU-h)** |
| **the packed route proper** (without MAG's data and landed checks) | 626 | 7,839 (2.18 CPU-h) | 351 | **3,903 (1.08 CPU-h)** |

- **The packed route proper is 50 % cheaper (2.18 → 1.08 CPU-h), and all-in is 27 % cheaper.**
  - The Low chain costs 5.7× less, the torsion 2.1× less and the frames 3.8× less.
  - Splitting `StN` cost 111 CPU-s more (eight processes' fixed cost, against 41 CPU-s whole): before it, the
    closure was 10,687 CPU-s (2.97 CPU-h) and the route proper 3,791 (1.05 CPU-h).
  - The Gram costs a little more, 395 against 322 CPU-s: the gate's 8 entry modules are kept for the invariance, and
    9 truncated modules are added.
- MAG's data (1.87 CPU-h, either route) is now 62 % of the total, and the Full chain (1,562 CPU-s) is 40 % of the
  route proper. The Full chain keeps the data box because the invariance needs the exact memo.
- Wall time: about 25 minutes for option 2's first 178 modules at 2 jobs, and 3 minutes for the `StN` split.
- **Not in the table:**
  - the failed attempts: the two whole-stage OOM kills (61.3 CPU-s) and the first `InvJ` build, superseded
    (7.7 CPU-s);
  - the Python generation:
    - the Low extract at 43×25: 84 s;
    - the Low mirror: 10 s;
    - the torsion, frame and invariance mirror: 218 s;
    - `mag_pk_gen_t.py`: about 105 s user per run, 4 runs;
    - `mag_prod_gen.py` for the Low chain: not timed.

**Checks.**
- `scripts/lint_sources.sh`: "OK" and "FROZEN-ANCHOR GUARD OK". The ABI-hash step stops on the seeded snapshot's
  missing `KAM.Frozen.Magnetic.Defs.MagAlpha` olean, as in "Result".
- The core was built serially. The package was built by the harness (above).

**Deviations and open points.**
1. **Line caps** (figures corrected by AUDIT-MAG-PACKED-GATE-2, and re-measured).
   - 19 Low ledger modules (`MagT.Jet.LowT.Led*`) have 7,184–26,270 lines: 294 k lines and 37.7 MB, against the
     gate's 87 modules, 2.89 M lines and 369.6 MB.
   - With the Full ledger (51 modules, 1.66 M lines, 215.4 MB), option 2's ledgers total 1.95 M lines and 253 MB,
     against the gate's 4.55 M and 585 MB.
   - 69 of the 70 ledger modules exceed 1,500 lines, with hex lines of up to 270 characters (the Full ledgers; the
     Low ledgers reach 268).
   - **184 other lines of option 2's closure exceed 100 characters, up to 1,189:**
     - 75 in the Low chain on the box, up to 1,074 (24 list-literal lines of `LowT/Data.lean` exceed 126, and 3
       of `LowT/Chain.lean`, up to 129);
     - 109 in the gate's Full chain, which option 2 keeps, up to 1,189 (`Full/Data.lean`, 4 lines over 126;
       `Full/Chain.lean`, 4 lines up to 129).
     - 35 of the 184 exceed 126 characters. The rest are LG00's templates with MAG's names.
   - **Not fixed in this build**, although item 6 of "For MAG" promised it. The wrap belongs in `mag_prod_gen`, and
     changing those sources would rebuild the chain and nearly every module after it. So it is left for the
     regeneration at landing, under the same ruling question as the ledgers ("For MAG", item 6).
   - Option 2's packed-stage modules (`MagT.PK.*`) are all within 1,500 lines and 100 characters: the generator
     asserts it.
2. **The frame `T` margin is thin:** 3.91184 against the claim 3.912. The box was NOT widened (the orchestrator's
   call: the claim is MAG's certificate's own). A mirror-only check at 50×30 (`opt2/mirror_50x30.txt`) gives:

   | box | window (slots) | Gram δ | `eps` | torsion margin | `T` edge (claim 3.912) | `T` margin |
   |---|---:|---:|---:|---:|---:|---:|
   | 43×25 (built) | 17,473 | 1.2e-7 | 3.0e-7 | 0.2261 | 3.911837 | 1.6e-4 |
   | 50×30 (mirror only) | 24,321 | 6.0e-9 | 1.5e-8 | 0.2263 | 3.911785 | 2.2e-4 |
   | 111×65 (the gate's data box) | 116,145 | 8.3e-12 (exact) | 2.0e-11 | | 3.911782 | 2.2e-4 |

   - All other checks pass at 50×30 too (L 2.47813, N 1.73786, Nt 2.87429; the invariance and energy are
     unchanged, on the full memo). 4,252 `DK` terms are dropped, against 5,144 at 43×25.
   - **A larger box cannot widen the `T` margin beyond about 2.2e-4.** The packed `T` bound converges to about
     3.91178, its value on the data box (the gate's mirror, `mirrors/tors_mirror.log`). So 50×30 already gives
     nearly all there is, and the margin is set by MAG's claim `bT` = 489/125 = 3.912 itself, not by the box.
   - 50×30 would cost a window 39 % larger (24,321 slots) for the Low chain, the Gram and the torsion.
3. **`TorsJ.StN` is split by entry** (run-opt2c, above): its entries peak at 1.43–1.83 GB, against 3.76 GB whole.

## Landing branch for main: `mag-core-land` (2026-11-02, 19:50 UTC): LANDED on main

**Landed** by the orchestrator after AUDIT-MAG-PACKED-GATE-2 (which covers `Trunc/`): `22baf9a16` "Land
mag-core-land …", merged into `origin/main` at `bfd3a0b0e`. `CertifiedCongr.lean` was kept in.

The orchestrator asked for a landing branch with only the generic core additions; MAG's data and packages are MAG's
call.
- **The branch:** `mag-core-land`, local and not pushed, in the worktree `/home/scott/KAM-dev-worktrees/mag-core-land`.
  It is one commit, `f4d432673`, on `origin/main` `d3fa788fd`.
- **Its content: 13 new files, 3,095 lines,** under `KAM/CertificateSharp/Packed/`:
  - `Shift/{Base,Node,Chain,Cons,Tors}.lean`: the shift spellings with their `…S_eq` lemmas, the balanced weight
    table (`rowsPackB`, `weightRevS_eq`) and the per-part lemmas (`stageAllS_of`, `trTCheckS_of`, …);
  - `JetLift.lean`, `JetConsLift.lean`: the lifted constant slots and the consumers that use them;
  - `JetConsLiftOf.lean` and `CheckParts.lean`: the from-parts lemmas;
  - `Trunc/{Gram,Tors,Route}.lean`: the truncated memos and their route;
  - `CertifiedCongr.lean`: `certifiedTorus_congr`/`_transfer`, `CertifiedTorus` from equal read fields. It is
    generic, and the bridge of "For MAG", item 3 uses it. It is the one file outside the orchestrator's list; drop
    it if it should wait.
  - Plus `KAM/Root/CertificateSharp.lean`, regenerated by `scripts/gen_root_imports.py`. That is its only change:
    `KAM.lean` and `README.md` are unchanged.
- **Byte-identical to `mag-packed`:** `git diff mag-packed mag-core-land -- KAM/CertificateSharp/Packed
  KAM/Root/CertificateSharp.lean` is empty.
- **Additive only:** every file is under 1,500 lines and every line within 100 characters. No existing `KAM/**.lean`
  is edited, and nothing under `KAM/Frozen/` or `manifest/` changes.
- **Not on it:** the generators (`scripts/packed/mag_*.py`), the handoff and the studies. They stay on `mag-packed`.

**Checks** (receipts in `docs/campaign/studies/MAG-PACKED-GATE/land/`):
- **Serial targeted build.**
  - The `.lake` is a hard-link copy of main's checkout, as for the other worktrees. Before building, Lake's dry run
    listed no existing module as out of date. The closure of the new modules is 322 `KAM` modules, all with
    oleans in main's `.lake`.
  - Then one `nice -n 5 lake build M` per 4 GB scope, in import order, while user anon memory was below 18 GB.
    Each build compiled exactly its module: one `Built` line each.
  - "ALL-OK": 13 modules, 83 s wall, 68.9 CPU-s, largest RSS 1.6 GB (`land/ledger_core.tsv`, `land/build.sh.txt`).
- **Rebased** onto `origin/main` `d3fa788fd`: the W clean-up landed meanwhile, and none of its files is in the
  closure.
  - `gen_root_imports.py` makes no further change.
  - `lake build --no-build` of the 13 modules: "All targets up-to-date".
- **Axioms:** 17 main results have `[propext, Classical.choice, Quot.sound]` or a subset (`land/axioms.txt`). Among
  them: `checkV2With_jetBaseLPackedJL_sound`/`_of`, `checkV2With_jetBaseLTPackedJLT_sound`/`_of`,
  `gramPackedCheckT_sound`, `torsRJT_sound`, `certifiedTorus_transfer`, `checkEmbedding_of`, `jetCheckL_of` and the
  shift equalities.
- **Lint** (`land/lint.txt`):
  - `scripts/lint_sources.sh` passes "OK" and "FROZEN-ANCHOR GUARD OK". Its ABI-hash step then stops on the missing
    `KAM.Frozen.Magnetic.Defs.MagAlpha` olean: main's `.lake` has none. This is environmental, as in "Result".
  - The same lint without the ABI step, as `land-side.sh` runs it with `NEW_ANCHORS_ABI_ONLY`, exits 0, before and
    after the rebase.
  - The branch's diff under `KAM/Frozen/` and `manifest/` is empty, so no anchor's ABI can change.
- **To land:** `land-side.sh mag-core-land`, with `NEW_ANCHORS_ABI_ONLY=1` for the ABI step. The branch adds no
  anchor.

## AUDIT-MAG-PACKED-GATE-1 (PASS WITH CHANGES): the changes made

The audit ran on `e0f2c0154`; those commits are not rewritten. The changes are in later commits.
- **C1, the bridge to `KAM.Magnetic.Data.Mag.base`:** built, with standard axioms ("For MAG", item 3). The receipts
  are in `docs/campaign/studies/MAG-PACKED-GATE/bridge/`: `Bridge.lean.txt`, `axioms.txt`, `compare.txt`,
  `ledger_bridge.tsv` and `lakefile.lean.txt`. For the audit, the package is `.lake/mag-packed/pkg3`.
- **C2, the cost wording:** MAG's 30–130 CPU-h is labelled their pre-freeze projection. The packed figures are stated
  as Lean CPU only, without the Python generation or the 0.30 CPU-h of failed attempts ("Result", the cost).
- **C3:**
  - the added `open` line is named in "Result";
  - `MagP.Data.Witness` is counted in the 807 modules but sits outside the theorem's closure ("The build",
    "Estimates");
  - `Shift/` is 1,253 lines (step 2 below);
  - the stale fields of `mag_witness_packed.json`: `frameMajorants`, `frame_parts`, `disp_min` and `exact.frame` were
    MAG's values for MAG's own claims. They now sit under `inherited_from_mag`, with a note, and a `checked` field says
    where each claim is checked (the kernel; `okB` is checked in the kernel through `refinedCore`, which contains
    `Q.okB`, and also in the Python mirror; corrected after AUDIT-MAG-PACKED-GATE-2).
    - `mag_witness_packed.py` writes it that way (`clean`, `--clean-only`). `WitnessP.lean` is unchanged.
    - Copies: `~/kam-data/mag-packed/witness/` (the old file is `mag_witness_packed.pre-clean.json`) and `mirrors/`.
- **The 8 GB exceptions** are recorded as the orchestrator's ruling of 2 Nov, about 15:05 UTC: one at a time, started
  only while user anon memory was below 12 GB ("Result").

## AUDIT-MAG-PACKED-GATE-2 (PASS WITH CHANGES): the changes made

The audit ran on `b8f77ec2d`, before the `StN` split, and found the bridge genuine, `Trunc/` sound and option 2 the
gate's statement. `mag-core-land` then landed on main (`bfd3a0b0e`). These are documentation fixes, in a later
commit; no history is rewritten.
- **C1, "one import change":** qualified in "For MAG", item 3. It holds only if MAG's data imports main's
  `KAM.Magnetic.Data.Format`. mag-pilot moves that module to `KAM.Magnetic.Support.Format`. Landing that move forces
  a re-emission and rebuild, and keeping both paths makes the Format modules clash. The way around it is the
  regenerate-under-MAG's-names alternative.
- **C2, the line-cap figures:** corrected in "Result" (deviation 1), "Option 2" (deviation 1) and "For MAG" (items 5
  and 6), and re-measured:
  - the gate: 286 non-ledger lines over 100 characters, up to 2,305 (15 over 126, list literals), and ledgers of
    4.55 M lines, 585 MB, width 270;
  - option 2's closure: 184 such lines, up to 1,189 (35 over 126), and ledgers of 1.95 M lines, 253 MB, width 270.
- **C3:**
  - the headroom of the gate's Full chain blocks, which option 2 keeps: five at 95–98.5 % of the cap (the audit
    counted four; `B17` is at 95.07 %), with the peaks sampled every 0.2 s ("Option 2", "For MAG" item 5);
  - the 11 closure modules without a build receipt, and the audit's replays of them at 4 GB, all exit 0 ("Result"
    estimates; "Option 2" cost);
  - `checked.okB` in `mag_witness_packed.json` (and in `mag_witness_packed.py`): checked in the kernel through
    `refinedCore`, and also in the Python mirror.
    - Re-recorded with `--clean-only` from `mag_witness_packed.pre-clean.json`; only that field changed. The
      previous file is `mag_witness_packed.pre-okB.json`.
    - Copies: `~/kam-data/mag-packed/witness/` and `mirrors/`.
  - "1.82 decades" is labelled as a Python-mirror figure ("For MAG" item 4, and step 1–2 findings).
- **Optional, not done:** a bridge for option 2's theorem, `certifiedTorus_transfer … MagP.mag_certifiedTorusT`.
  The audit elaborated it in 3.5 CPU-s with standard axioms. Building it here would need the bridge package to
  require option 2's package as well.

## For MAG: taking the packed torus to the frozen `KAM.Magnetic.magnetic_barrier`

**What the gate supplies, and where it plugs in.**
- `MagP.mag_certifiedTorus` gives `CertifiedTorus base ωstar` for every `ωstar` of the certificate's box that is
  Diophantine, for `base = MagP.Data.base`. This is the black box's output: the `hT` of the SO graph glue
  (`KAM.SpinOrbit.soGraph_exactTorus_of_certified`, `soRotBarrier_of_certified`; "from either certifier"). On the
  landed route, MAG would get it from `checkV2With_sound` and a kernel run of `checkV2With`. Only that run is
  replaced.
- The glue's other inputs do not change, and the packed route does not supply all of them:
  - `checkStatic base = true`: the package proves it (`MagP.magStatic`, 4 CPU-s), or MAG re-runs it on its own
    certificate;
  - `checkSoGraph cert = true`: the graph check with its SOS residuals. It is not on the packed route; it is MAG's
    landed check, with main's `KAM.Magnetic.Data.CsegGraph`;
  - the frequency facts for `ωstar`: MAG's Frequency module.
- The clock and extended-Hamiltonian glue to the frozen statement (`magHamC`, frequency `![magAlpha, 1]`) is MAG's
  own work, and the same on either route.

**1. Core files: LANDED on main** (`22baf9a16`, merged at `bfd3a0b0e`, after AUDIT-MAG-PACKED-GATE-2).
- All new files, 3,095 lines in the core library `KAM` (section "Landing branch"):
  - `KAM/CertificateSharp/Packed/Shift/{Base,Node,Chain,Cons,Tors}.lean`;
  - `JetLift.lean`, `JetConsLift.lean`, `JetConsLiftOf.lean`, `CheckParts.lean` (same folder);
  - `CertifiedCongr.lean` (same folder, new with this note): the field-wise bridge, item 3;
  - for option 2 (recommended, item 5): `Trunc/{Gram,Tors,Route}.lean` (same folder, 1,098 lines).
- They import only main's landed packed layer, so MAG's packages can build on main as it is now.
- The generators: `scripts/packed/{mag_data_emit, mag_jet_extract, mag_jet, gmpmul, mag_prod_gen, mag_tors,
  mag_witness_packed, mag_pk_gen, mag_bridge_gen, mag_run, mag_cost}.py`, and for option 2 `mag_tors_t`,
  `mag_pk_gen_t` and `mag_cost_t`. They import LG00's generators, all already on main
  (`jet_low_gen`, `jet_gate_gen`, `gen_packed`, `gen_cert`, `run_packed`, `py_capped.sh`), and patch them in memory
  only.

**2. What MAG imports.**
- **The theorem:** `MagP.PK.Main` (`MagP.mag_certifiedTorus`); optionally `MagP.PK.Landed.Static`
  (`MagP.magStatic`).
- **The package, 807 modules (806 in the theorem's closure):**
  - MAG's data `MagP.Data.*`: 168 modules, MAG's emitter output renamed (167 of them in the closure: MAG's own
    witness module `MagP.Data.Witness` is not imported);
  - the jet `MagP.Jet` and its bridge `MagP.JetBridge` (`magHamExpr.jet = magJet`);
  - the witness `MagP.WitnessP`;
  - the chains `MagP.Jet.{Low,Full}.*`: 393 modules;
  - the packed stages `MagP.PK.*`: 243 modules.
- **With option 2 (recommended, item 5):** the theorem `MagT.PK.Main` (`MagP.mag_certifiedTorusT`, same statement).
  Its closure has 531 modules: 345 of the gate's package (MAG's data, the landed checks, the jet, the witness, the
  Full chain, the full-box memo and Gram entries) and option 2's 186 (`MagT.*`: the Low chain on the box, 68; the
  packed stages, 118). The gate's Low chain and its Gram core, torsion and frames are not needed.
- **Placement.** These modules import application data, so by D51 they cannot be core. Two options:
  - an opt-in package outside the library that requires the core, as now and as LG00's chain package;
  - modules under the `KAMMagneticBarrier` application's prefix `KAM.Magnetic.Data` (e.g.
    `KAM.Magnetic.Data.Packed.*`), built through `scripts/prebuild_heavy.py --lib KAMMagneticBarrier`.
- **Pins.** The input is MAG's JSON at mag-pilot `0098a031` (`certificates/magnetic/`, whose SHA256SUMS pass). The
  emitter blob and the hashes are in `MagP/Data/EMIT.json`. A new certificate (another `err`, box or precision)
  means regenerating: about 2.2 CPU-h for the packed route, plus the data.

**3. The bridge to MAG's own certificate constants: built** (AUDIT-MAG-PACKED-GATE-1 C1; 2026-11-02, 18:41 UTC).
- **The theorem** `MagB.mag_certifiedTorus_mag` (`.lake/mag-packed/pkg3/MagB/Bridge.lean`, 76 lines; copy
  `docs/campaign/studies/MAG-PACKED-GATE/bridge/Bridge.lean.txt`):
  `∀ {ωstar : Fin 2 → ℝ}, FreqEncloses 2 KAM.Magnetic.Data.Mag.base.freqBox ωstar →`
  `IsDiophantine ↑KAM.Magnetic.Data.Mag.base.params.γ ↑KAM.Magnetic.Data.Mag.base.params.tau ωstar →`
  `CertifiedTorus KAM.Magnetic.Data.Mag.base ωstar`.
  - `#print axioms MagB.mag_certifiedTorus_mag`: `[propext, Classical.choice, Quot.sound]`, and the same for the
    field lemmas (`bridge/axioms.txt`).
- **MAG's constants under MAG's own names.** MAG's data modules do not exist yet, so a third scratch package holds
  them: `.lake/mag-packed/pkg3` («kam-magb», root `MagB`, opt-in). It requires the core and the gate's package,
  read only (`bridge/lakefile.lean.txt`).
  - `mag_data_emit.py --keep-ns --root=MagB` runs MAG's emitter on the same JSON. It keeps the namespace
    `KAM.Magnetic.Data.Mag` and adds no `open` line. It changes only module paths: the import lines
    `KAM.Magnetic.Data.Mag.X` become `MagB.Data.X`, and the Format import becomes main's, as in the gate.
  - So the declarations are MAG's: `KAM.Magnetic.Data.Mag.base`, `.emb`, `.freqBox`, `.weightH`, `.magErr`, ….
  - The 168 files equal the gate's `MagP.Data.*` after mapping the module prefix, the namespace line and the gate's
    added `open` line: "168 files; 168 identical" (`bridge/compare.txt`).
- **When MAG lands its data** under `KAM/Magnetic/Data/Mag/`, only the bridge's import `MagB.Data.Cert` changes, to
  MAG's `Cert` module, **provided MAG's data imports main's `KAM.Magnetic.Data.Format`.** The statement and the
  proof name declarations, not modules, so neither changes. (Qualified after AUDIT-MAG-PACKED-GATE-2, C1.)
  - **The Format module.** mag-pilot `0098a0310` moves main's `KAM/Magnetic/Data/Format.lean` to
    `KAM/Magnetic/Support/Format.lean`: same text, namespace `KAM.Magnetic.Data`, constants `tm`, `unzero`,
    `natChunks`, `ratOf`, …. MAG's emitter imports the new path in 154 files. The gate's `MagP.Data.*` and the
    bridge's `MagB.Data.*` were emitted against main's path (`mag_data_emit.py` rewrites that import).
  - **If MAG lands the move,** the gate's package loses an import. `MagP.Data.*` must be re-emitted and everything
    downstream rebuilt: the gate's closure (806 modules) or option 2's (531).
  - **If both paths exist,** the two Format modules declare the same constants and cannot be imported together,
    which the bridge needs.
  - **The way around it** is the alternative below: regenerate the packed modules over MAG's own data, under
    MAG's names and MAG's Format path, so that there is one data tree and no bridge.
- **The form: field-wise, on the named constants.** The certificates are never compared whole, and the advice books
  are never compared.
  - One lemma for each field that `CertifiedTorus` and the soundness hypotheses read. Each is stated on the named
    constants of the two namespaces and proved by `show … from rfl`:
    - `base_params`: `magParams magErr magDisp` on both sides;
    - `base_ham`: the same `KAM.Magnetic.magHamExpr`;
    - `base_weightH`, `base_freqBox`, `base_emb`: the named constants `weightH`, `freqBox`, `emb` (2,407 terms);
    - `base_centre`, `base_radius`: the literals of `Cert.lean`;
    - `base_K`: `unfold TorusCertificate.K; rw [base_emb]`.
  - Then `certifiedTorus_transfer base_params base_ham base_weightH base_centre base_radius base_K base_freqBox
    MagP.mag_certifiedTorus hω hdio` (`KAM/CertificateSharp/Packed/CertifiedCongr.lean`).
  - `MagB.Bridge` builds in 7.6 CPU-s at a 0.57 GB charged peak.
  - Generated by `scripts/packed/mag_bridge_gen.py`. It reads the literal `centre` and `radius` from the emitted
    `Cert.lean`, and asserts the spelling of the other fields of `base`.
- **Build** (`scripts/packed/mag_run.py … MagB.Bridge --pkg .lake/mag-packed/pkg3 --jobs 2 --anon-gb 18`, 4 GB cap):
  "DONE: 168 passed, 0 failed []". That is the 167 data modules of the closure and `MagB.Bridge`.
  `MagB.Data.Witness` is not imported, so it was not built.
- **Cost.** MAG's data is built twice in one environment.
  - The MAG-namespace copy took 2.38 CPU-h, with a charged peak of 1.04 GB (`bridge/ledger_bridge.tsv`).
  - The same 167 modules took 1.76 CPU-h in the gate's run.
  - The machine was loaded (load average about 17 on 16 cores), and the large advice books ran about 1.5× slower per
    module. So 1.8–2.4 CPU-h is the range.
- **Earlier probe.** `MagP.Probe.Bridge` (`adopt/`) tried the same transfer on a copy of `base` whose fields
  differ where the black box does not read them.
- **Not used: the whole-term form `:= MagP.mag_certifiedTorus hω hdio`.** LG00B used this form: its copy had no
  advice, so unification failed fast and fell back to the fields `CertifiedTorus` reads. Here the two certificates
  are equal in every field, so unification would walk both data trees in the elaborator and in the kernel, including
  the 16.6 MB of advice books. This is unmeasured, and it risks the default heartbeats.
- **Alternative without a bridge.** Regenerate the packed modules over MAG's own data namespace, so that they state
  `CertifiedTorus KAM.Magnetic.Data.Mag.base ωstar` directly; the data is then built once.
  - This needs the generators' root `MagP` made a parameter: about 40 occurrences in `mag_pk_gen`, `mag_prod_gen`,
    `mag_witness_packed` and `mag_data_emit`. It is a small change, and I can make it.
  - The rebuild costs about 2.2 CPU-h. I recommend this path if MAG adopts after option 2, which regenerates anyway.

**4. The witness MAG must use:** `MagP.refinedWitP`, in module `MagP.WitnessP`, from
`scripts/packed/mag_witness_packed.py`, which calls MAG's own `okB_at` and `refinedCore`.
- **Its claims:**
  - frame claims `bL = 2479/1000`, `bN = 869/500`, `bNt = 23/8`, `bT = 489/125`: the packed route's weighted ℓ¹
    bounds, rounded up;
  - Hamiltonian claims: MAG's.
- **What passes:** `okB` and `refinedCore`, both in the kernel (`MagP.magRefinedCore`; `refinedCore` contains
  `Q.okB`). The route margin is 1.82 decades (MAG's witness: 1.94): a Python-mirror figure
  (`mag_witness_packed.py`, `log10_err_over_thr`), not a kernel one.
- **Why not MAG's `refinedWit`:** its frame claims are the landed corner bounds, 4–7 % tighter, and the packed frame
  tests reject them.
- **Why it does not matter for the statement:** the witness is `checkV2With`'s second argument, not a field of the
  certificate. `CertifiedTorus` does not mention it, so neither does the frozen statement.
- A packed corner bound in the core would let MAG's own witness pass. It is not needed.

**5. The 8 GB exceptions: option 2 removes them; adopt option 2.**
- The gate's route needs 8 GB for 26 modules: the Gram defect entries, the torsion stage entries and the frame sup
  norms. Built under the 4 GB rule, MAG's library would need the same exception.
- Option 2's closure was built entirely at the 4 GB cap. The largest sampled charged peak is 4.23 GB, a gate Full
  chain block (3.94 GiB, 98.45 % of the cap); option 2's own modules peak at 3.29 GB.
  - Five Full chain blocks ran at 95–98.5 % of the cap (section "Option 2", headroom). MAG building under the
    4 GB rule should expect that, or split the Full chain's blocks smaller.
- Option 2 also halves the packed route (1.08 CPU-h against 2.18) and cuts the ledgers' source from 585 MB to 253
  MB (section "Option 2").
- So adopt option 2, after its core lands (`Trunc/`, item 1), and build serially through the capped driver.

**6. A ruling is needed: line caps for the generated ledgers.**
- 137 of the 138 ledger modules (`Jet.{Low,Full}.Led*`) have 7,352–61,684 lines, with hex literal lines of up to 270
  characters. Together they are 4.55 M lines and 585 MB of source.
- LG00's released chains are the same: `LG00Chains/TP/Jet/Full/Led14.lean` has 125,750 lines.
- Other generated lines over 100 characters (corrected by AUDIT-MAG-PACKED-GATE-2):
  - in the gate's package, 286, up to **2,305** characters: 271 template lines of at most 126, and 15 longer lines,
    list literals in `Jet/{Low,Full}/Data.lean` and `Chain.lean` lines up to 129;
  - in option 2's closure, **184**, up to **1,189**: 75 in its Low chain (up to 1,074) and 109 in the gate's Full
    chain (up to 1,189); 35 of them exceed 126.
  - Fixable in the generators: wrap the templates and split the list literals. Not done in option 2's build
    (section "Option 2", deviation 1).
- Option 2's ledgers: 70 modules, 1.95 M lines, 253 MB, hex lines up to 270 characters.
- **The question for the owner** (V2-PACKED owner question 1, still open, now for MAG): may generated packed-literal
  data modules exceed the 1,500-line and 100-character caps?
  - Either in an opt-in package outside the sources, as now, or in the repository under `KAM.Magnetic.Data`.
    `APPLICATIONS.md` requires an application package to pass the core's rules, the 1,500-line cap included.
  - Without a waiver, the ledgers must be split into about 3,000 modules of at most 1,500 lines. At about 5 CPU-s
    of fixed cost each, that adds about 4 CPU-h: more than the route costs now.
  - V2-PACKED's chunked literals (§1: 72-digit chunks joined by `natJoin`) respect the line width but not the line
    count.
  - Option 2's smaller Low box cuts the Low ledger from 369.6 MB to 37.7 MB. The Full ledger (215.4 MB) keeps the data
    box. Option 2's 70 ledger modules have 1.95 M lines in all, and 69 of them exceed 1,500 lines: without a
    waiver, splitting them would mean about 1,300 more modules, about 1.8 CPU-h of fixed cost.

## Progress after the ruling (orchestrator, ~11:45 UTC: option 1, shifts in new files; the probe first)

**Correction to step 0.** Low, Gram and torsion do not fit at a small box after all. The core's exact `DK` memo
(`pgEntryOk`, `ptPackOk`) must hold the embedding's whole support, 223 × 131 keys. The rounded torsion packs
everything on one box, and the Low jet must use that same box (`jetLowOk`: `layoutEq jd.jb.Lb rb.Lb`). So the whole
route runs at the data box: windows of 116k slots, about 45 Mbit. The shift variants cover all of these stages.

**1. Memory probe** (`docs/campaign/studies/MAG-PACKED-GATE/feasibility/normprobe/`, 11:47 UTC):
- the landed weight table `weightRev` is killed by the 4 GB scope at 116k and at 161k slots;
- a table built by halving the row list passes: the whole norm costs about 0.5 s over the import at 161k slots;
- at LG00's size the two tables are equal (checked in the kernel).
- So the balanced table is needed, and it is enough.

**2. The shift layer: new core files, standard axioms** (`KAM/CertificateSharp/Packed/Shift/`, 1,253 lines at the
gate):
- `Base`: the window-sized leaves as shifts (`periodicS`, `boxPatS`, `boxOkS`, `digitShiftS`, `packAbsS`, the
  halved weight table `weightRevS`, `packNormS`, `pnormS`, `pcUnitS`, `pcUnitSubS`, `zPartS`, `zResS`, `slotAtS`,
  `jSpreadS`), each with an equality lemma `…S_eq` to the landed definition;
- `Node` and `Chain`: the jet node operations, segments, character and Taylor blocks. The block check
  `JBlockT.okS` implies the landed `ok` (`JBlockT.okS_ok`; it returns `false` only on `inv`/`sqrt` witness blocks,
  which MAG's program does not have);
- `Cons`: the invariance row and the energy test;
- `Tors`: the Gram core, the rounded torsion stages, `trTCheck`, `trYCheckJ` and the frame tests.
- Every generated check is proved as `rw [← …S_eq]; decide +kernel`, so the landed soundness theorems apply
  unchanged. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` (`…/shift/axioms.txt`).

**3. MAG's data, from MAG's own emitter.** `scripts/packed/mag_data_emit.py` runs `mag_sofx_lean.py`
(read from `origin/mag-pilot`) and changes only the namespace (`KAM.Magnetic.Data.Mag` becomes `MagP.Data`) and
the import `KAM.Magnetic.Support.Format` (mag-pilot's path) to main's `KAM.Magnetic.Data.Format` (the same file).
The result is 168 modules and 16.6 MB, of which 143 are the advice books. The packed route never evaluates them, but
the certificate's own definition includes them. They take 30–70 s each, about 1.6 CPU-h in all, which is MAG's cost
on either route.

**4. 23 core modules were missing from this worktree's build snapshot** (the Magnetic and SpinOrbit chain,
`Certificate.Clock`, `Positivity`, `Model.FixedEq`, `Kernel.SegDefs`). They were built serially: 57 CPU-s
(`~/kam-data/mag-packed/corebuild/ledger.tsv`).

**5. The jet literal and its bridge.**
- `MagP.magJet` (810 operations) comes from `adv_jet.jet(2, mag_ham_expr())`.
- The bridge `magHamExpr.jet = magJet` (`HamJet.eq_of_segBeq`, `decide +kernel`) passes in 4.9 CPU-s
  (`…/jetbridge/`). So the Python mirror of the jet compiler agrees with Lean's.

**6. Generators** (new scripts; the LG00 generators are unchanged and are imported, with patches made at import):
- `mag_jet_extract.py`: the chain input from MAG's JSON (program, live slots, leaves) on a rectangular box;
- `mag_jet.py`: `jet_low_gen`'s mirror on the rectangular box, with GMP products (`gmpmul.py`, via ctypes) and a
  cached `periodic` computed by doubling;
- `mag_tors.py`: the Gram, torsion, frames and invariance mirrors from MAG's JSON;
- `mag_prod_gen.py`: the chain modules (`okS` blocks, `jSpreadS` ledger) and the jet literal;
- `mag_pk_gen.py`: the data, stage, consumer and assembly modules, and the final theorem `mag_certifiedTorus`.
- Measured so far: the Gram core mirror passes, with δ = 8.3·10⁻¹² and β = 2.47 (MAG's landed mirror: β = 2.47).

## Build status (2026-11-02, 14:50 UTC)

Package `.lake/mag-packed/pkg` (opt-in, not on any branch's library): 753 modules. Ledgers and the cost by stage are
in `docs/campaign/studies/MAG-PACKED-GATE/build/`.

**Kernel-checked so far:**
- **The whole Full chain:** 91 blocks, 51 ledger parts, `jetFull_check` and `jetFull_check_cert`, the latter at the
  certificate's jet through the bridge.
- **The jet bridge:** `magHamExpr.jet = magJet`.
- **The Low chain except one block:** 145 of 146 blocks and all 82 ledger parts.
- **The invariance guard and all four invariance rows** (`ivRowOk`, through `ivRowOkS`), and the energy parts.
- **Gram:** the eight boundary entries, the guard and the four witness norms.
- **Torsion and frames:** the 16 D²K entries, the layout, norm and packing guards, and frames L and N.
- **MAG's landed checks (needed on either route):** `checkStatic`, `checkHamBounds`, `checkHamClaim`,
  `refinedCore`, and `checkEmbedding` from its eight conjuncts (`checkEmbedding_of`; the whole check is killed at
  4 GB).

**Blocked by the 4 GB per-process cap.** These are window-scale matrix checks: each entry of a stage computes 4–8
products on the 116k-slot window, two window norms, and decodes memo lists of 1–5k terms.
- **The rounded torsion stages:** N, DL, DG, C and DGi as whole stages, and the XN entries. They are killed at
  4.2–4.3 GB.
- **The averages of T and Y.** The generator now emits them per entry (`trTCheckS_of`, `trYCheckJS_of`).
- **`sup |T|`.** The generator now emits it from per-entry norm values (`trFrameTOkS_of`).
- **The four Gram defect entries `pgDnS i j`**, already per entry. Each takes 10 products on Gram windows of up to
  261k slots, and is killed at 4.0–4.2 GB.
- **One Low Taylor-step block** (6 heavy steps). Regenerating at `--taylor=2` fixes it; the Full Taylor steps passed
  at 4.0–4.23 GB.

**Measured cost so far: 3.25 CPU-h in all.**
- 1.76 CPU-h is MAG's certificate data, of which 1.73 CPU-h is the advice books, which the packed route never
  evaluates.
- 1.47 CPU-h is the packed route, including everything built above.
- MAG's own pre-freeze projection for the landed route (an estimate, not a measurement) is 30–130 CPU-h
  (`docs/explorations/mag/FREEZE-PROPOSAL.md` on mag-pilot).

**Ways forward (for the orchestrator):**
1. **A higher per-process cap for the window-scale consumer modules** (about 60 modules, serial, e.g. 8 GB). This
   finishes the gate with no further core work.
2. **A truncated `DK` memo in the core.** A memo check that allows box truncation with the dropped weight in the
   radius would let Gram and torsion, and with them the Low jet, run on a small box (e.g. 55 × 33: the margins are
   0.22 and 0.23). The windows would shrink about 10×, so everything fits in 4 GB and runs faster. The Full chain and
   invariance keep the data box. Estimate: 400–800 lines of new core.

## Steps 1–2: what the MAG route needed beyond LG00's (findings)

**A. Constant wanted slots (new core: `JetLift.lean`, `JetConsLift.lean`, 608 lines).**
- The landed packed consumers require every wanted jet slot to be a box node (`jetWantedOk`: `!u`).
- MAG's Hamiltonian is linear in `J`. So `∂_J H = 1` is the program's constant `1`, and its structurally zero second
  derivatives point at the constant `0`. The chain computes these on the one-slot layout, and the landed guard
  rejects them; LG00's Hamiltonian had none.
- `jetSlotsL` lifts a constant to the box by the unit at the box's zero slot (`jUp`'s soundness). `jetCheckL` and
  `jetPackedL_sound` give the same contract as `jetPacked_sound`.
- `JetConsLift` restates the four consumers, `jetBaseL` and `routeARefinedPackedJL` with the lifted slots. They are
  copies of the landed ones with only the jet source changed, since the inner checks take any slots.
- The end to end theorem is `checkV2With_jetBaseLPackedJL_sound`. Any certificate whose Hamiltonian is linear in an
  action needs this, so it is not specific to MAG.

**B. Frame claims.**
- The packed frame tests bound each entry by its weighted ℓ¹ norm. The landed tests use the joint corner bound
  (`rowCornerLeq`), which is 4–7 % sharper on MAG.
- MAG's claims `bL`, `bN`, `bNt`, `bT` are the landed values rounded up, so the packed tests reject them.
- The witness is untrusted input to the certifier, and `CertifiedTorus c ωstar` does not mention it. So the gate uses
  `MagP.refinedWitP`, produced by `mag_witness_packed.py` with MAG's own functions (`okB_at`, `refinedCore`):
  - its frame claims are the packed bounds rounded up (2.479, 1.738, 2.875, 3.912);
  - its Hamiltonian claims are MAG's;
  - `okB` and `refinedCore` pass, the certificate's `disp` stays admissible, and the route margin is 1.82 decades
    (MAG's: 1.94; Python-mirror figures).
- The theorem is still about MAG's certificate `MagP.Data.base`. A packed corner bound in the core would let the
  packed route accept MAG's own witness; that is future work.

**C. Invariance is not tight on the packed route.** The packed rows are 1.2–1.5·10⁻²³ against err = 7.3·10⁻²², about
50× below. MAG's landed 7.29·10⁻²² comes from the landed checker's per-product rounding, not from the torus.

**D. The box.** The core's exact `DK` memo makes the Gram, torsion and Low-jet box hold the whole embedding support
(223 × 131 keys; `jetLowOk` ties the Low jet's layout to the torsion's). So both chains run at 111 × 65, with
windows of 116k slots and slot widths of 392 (Low) and 384 (Full) bits.

**E. Python tooling at this size** (all new files; LG00's scripts are imported and patched in memory, unchanged on
disk):
- CPython's Karatsuba takes 27 s for a 46.5 Mbit product. `gmpmul.py` calls the system GMP through ctypes:
  0.32 s, exact.
- `periodic` by doubling, with a cache: 8× faster per call, and repeats are free.
- The ledger literal is assembled from bytes (linear), and the `jSpread` mirror multiplies by `2^x − 1` as a shift.
- The Low mirror peaks at 6.0 GB RSS under the 8 GB cap.

## Step 0: feasibility (2026-11-02, 11:16–11:45 UTC)

**Verdict: CONDITIONAL.**
- **What fits as is at P = 128:** the Low chain, Gram, torsion and frames. Their boxes are chosen by tolerance and
  sit well under the kernel's limit.
- **What does not fit as is:** the Full chain. It must hold the certificate's whole Fourier box, and its product
  window is 46–67 Mbit, which is 2.8–4.0× the `Nat.pow` exponent limit of 2^24 bits.
- **No split of the window is needed.** Measured, the kernel handles numbers this large: only `Nat.pow` is limited,
  and only by its exponent. Shifts, products, masks and `%` on a 70 Mbit number take 0.43 CPU-s and 0.56 GB.
- **The fix is new core files, not a redesign:**
  - spell the window-sized powers of the landed packed checks as shifts (`2 ^ e` as `1 <<< e`), with equality
    lemmas, so the existing soundness proofs carry over unchanged;
  - give the window's packed norm a weight table that does not cost gigabytes at this size.
- **Kernel memory per process at MAG's Full window is the open risk.** The memory probe is written but could not
  run: the user systemd manager stopped at 11:26 UTC (below).

Receipts: `docs/campaign/studies/MAG-PACKED-GATE/feasibility/`; the sizes come from `scripts/packed/mag_feasibility.py`.

### Checksums

`sha256sum -c SHA256SUMS` passes for all six JSON files (`feasibility/sha256sums_check.txt`).

### The program is small

MAG's jet program is `adv_jet.jet(2, mag_ham_expr())` (`feasibility/program.txt`):
- 810 operations in all;
- **Full** (invariance `d1` and energy `v0`): 180 live slots and **14 genuine products** (model × model), plus 73
  scalar products and 8 character operations;
- **Low** (torsion `d1`, `d2`): 358 live slots and **27 genuine products**.

LG00's chains have about 345 genuine products each (V2-PACKED §12.6), so MAG's are 12–25× shorter. MAG's cost will
come from the size of its boxes, not the length of its chains.

### Box and window sizes

The support of the embedding is a thin band along the resonance directions (2, −1), (3, −2). Its ℓ∞ bounding box
in the certificate's keys is large and mostly empty: 2,407 keys in a 223 × 131 box, i.e. 8 %.

For each threshold below, the box holds every coefficient whose weighted size is above it. The product window is
the jet layout's `Lw`, 4H + 1 slots per axis. LG00's Full book has slot width w = 400.

| weighted threshold | box (k, l) | window slots | Mbit at w = 400 | fits 2^24? |
|---|---|---:|---:|---|
| 10⁻¹⁰ | 34 × 20 | 11,097 | 4.4 | yes |
| 10⁻¹² | 43 × 25 | 17,473 | 7.0 | yes |
| 10⁻¹⁵ | 55 × 33 | 29,393 | 11.8 | yes |
| 10⁻¹⁸ | 68 × 40 | 43,953 | 17.6 | no (1.05×) |
| 10⁻²² | 88 × 52 | 73,777 | 29.5 | no (1.8×) |
| 10⁻²⁶ (the data's own truncation) | 111 × 65 | 116,145 | 46.5 | no (2.8×) |
| the landed Full's largest input layout | 130 × 77 | 160,989 | 64.4–67.0 (w 400–416) | no (3.8–4.0×) |

The largest window under the limit at w = 400 has 41,943 slots. LG00's windows were 10.2k slots (Low) and 37.2k
slots (Full, 14.9 Mbit).

**Low and the non-jet stages fit.**
- The landed Low already rounds each product at a relative budget of 10⁻⁸ (remainders sum to 1.7·10⁻⁶).
- The claim's tightest slack is about 6·10⁻⁵ relative (`d2x`, `d2h` against `checkHamBounds`), and the torsion and
  Gram margins are 0.23 and 0.22.
- A Low box at 10⁻¹⁰–10⁻¹² (34 × 20 to 43 × 25, 4.4–7.0 Mbit) is therefore ample. It is LG00's Low size, with 27
  genuine products instead of about 345.
- Gram, torsion and frames take their boxes from the same tolerances.

**Full does not fit.** Invariance is the binding check:
- its rows are 1.24·10⁻²³, 0, 7.29·10⁻²² and 4.61·10⁻²² against err = 7.3·10⁻²²;
- the margin is 1.27·10⁻²⁴, 0.17 % of err (LG00's T′ margin was about 0.1 %);
- so the Full box may drop at most about 10⁻²⁵ of weighted mass in total, over all reduces.

That needs the data's whole box at least (111 × 65). The landed Full multiplies inputs up to ±130 × ±77, and keeps
outputs up to ±169 × ±99 at its 10⁻²⁷ rounding budget. The packed Full window is therefore 46.5–67 Mbit.

Three things do not avoid this:
- **Raising err:** to about 10⁻²⁰, within the route's threshold of 10⁻¹⁹·¹⁹, is a certificate change for the MAG
  orchestrator. It still leaves about 88 × 52 (29.5 Mbit, 1.8×).
- **P = 64:** excluded by the brief.
- **Lower slot widths:** the width is set by 2P plus the load and weight bits, so the floor is about 330 bits.

### What limits the kernel (measured)

Lean v4.35.0, no imports, each test under the 4 GB scope (`feasibility/kernel/results.txt`):

| expression | result |
|---|---|
| `2 ^ (2^24 + 8)` | **refused**: "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment variable" |
| `(2 ^ (2^23)) ^ 3`, a 25.2 Mbit result | accepted |
| `1 <<< (2^24 + 8)` | accepted |
| product of two 16.8 Mbit numbers; `>>>`, `&&&` on 25 Mbit | accepted (0.28 s for the file) |
| MAG scale: `(1 <<< 46.5M) − c` times `(1 <<< 23.25M) + c`, a 69.8 Mbit product, then `>>>` and `%` | accepted, **0.43 s user, 564 MB** |
| negative control (a false equation) | fails, as it must |

So the limit is `Nat.pow`'s exponent, not the size of numbers. The earlier reading "numbers over 2^24 bits are
refused" (kamx-hd-layer; V2-PACKED §12.3 "numeral cap") is too strong.

The landed packed checks stop at MAG's window size because they spell window-sized powers with `Nat.pow`. These
definitions take `2 ^ e` with e proportional to the window's bits:
- `Digits.periodic` (`2 ^ (w * N)`), used by `Round`, `Norm.packAbs`, `Box`, `StageZ` and `JetIngest.spreadStep`;
- `Enc.pcUnit` and `Complex.pcUnitSub` (`2 ^ (w * p)`, p the box's zero slot, about half the window);
- `Round.loadOk` (`< 2 ^ (w * N)`) and `Round.natDigitsSh`;
- the bound of `Box.boxOk`;
- `Avg`'s `bmod (2 ^ (w * (p + 1)))`.

### Options for the Full chain

1. **(Recommended) Cap-free spellings, in new core files under `KAM/CertificateSharp/Packed/`.**
   - `pow2 e := 1 <<< e` with `pow2 e = 2 ^ e` (`Nat.shiftLeft_eq`, `one_mul`).
   - Parallel executable definitions down the call tree of the Full chain's checks (`periodicS`, `pcUnitS`, …, up
     to the segment and consumer checks the generated blocks call), each with an equality lemma to the landed
     definition. The landed soundness theorems then apply unchanged.
   - Estimate: 600–1,200 lines, mostly mechanical: about 30–60 definitions, and induction for the recursive ones
     (`natDigitsSh`, `spreadAux`, `rowsPack`).
   - The Low chain and the other stages keep the landed definitions.
2. **`LEAN_NAT_MAX_SIZE` raised for the Full chain's processes.** No Lean change for the limit. But every replay of
   these kernel checks (a Lake rebuild, an external checker) must set the variable. It reverses the earlier
   decision "no `LEAN_NAT_MAX_SIZE` change" (V2-PACKED §12.8), so it needs an owner ruling.
3. **Split windows (sub-box bands), as the brief proposed.** Now unnecessary, since the kernel computes at full
   size. It would be 2,000–3,500 lines (banded nodes, products, reduces and consumers). Not recommended.

**Common to options 1 and 2: memory per process.**
- The landed window norm builds its weight table `weightRev` by `rowsPack`, one accumulator step per row. kamx-hd-layer
  measured +2.0 GB per process at a 45k-slot window.
- Extrapolated to MAG's 116k–161k slots: +5–7 GB, over the 4 GB cap. Needed: a balanced or banded construction of
  the table, about 150–300 lines; kamx-hd-layer's `weightRevB` halved the cost.
- Box nodes of 5–8k terms are 3–4× LG00's, so Full segments get a few genuine products each. With 14 products, that
  is about 4–6 segments.

**The probe that settles memory**
- `~/kam-data/mag-packed/normprobe/` (runner `run.sh`): the landed `weightRev` and `packNorm` at windows of 37k (LG00 control), 116k and 161k
  slots. `LEAN_NAT_MAX_SIZE` is raised for the probe only.
- It is written but not run.

### Blocker for running anything capped

At 11:26 UTC the user systemd manager of `scott` stopped:
- `/run/user/1004` is gone, and `loginctl show-user scott` reports "not logged in or lingering";
- so every `systemd-run --user --scope` fails with "Failed to connect to bus", with or without the exported
  variables;
- the Lean caps and `py_capped.sh` both need it.

Only an administrator's `loginctl enable-linger scott`, or a new login session, brings the scopes back. I started
no uncapped process.

### Plan after the ruling

- **Step 1, which needs no ruling:**
  - emit the LG00-format tree from `mag_cert.json` (mag-pilot has `scripts/magnetic/mag_sofx_lean.py`; read only);
  - generalize the generators to rectangular boxes (the core's layouts and `JetIngest` already take per-axis
    extents; the generators fix a square H);
  - build Gram, torsion and frames, then the Low chain.
- **Step 2:** the Full chain with option 1 (or 2), after the memory probe.
