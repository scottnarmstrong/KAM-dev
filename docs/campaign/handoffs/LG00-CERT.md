# LG00-CERT handoff

Brief: `/home/scott/kam-tools/briefs/LG00-CERT.md` (Opus). Branch `lg00-cert` (main + `lg00-prep`), local commits only;
never to be merged into main's library. LOCAL-COMMON, AGENTS.md hard rules and the orchestrator's disk rules apply.
This file holds the **LG00-CERT-T1** section (stage T′, in progress; newest first) and the **LG00-CERT-PILOT**
section (the budget gate).

## LG00-CERT-T1 (in progress)

Order (orchestrator): (1) final statement draft; (2) the splits, each probed at L = 8; (3) L = 20 data; (4) the
shard run (≤ 2 kernel shards, each Lean process < 6.2 GB, ledger of CPU-s and peak RSS per shard, private build
outputs deleted after each check); (5) frames, `checkHamClaim`, `refinedCore`, final assembly.

### Status

- (1) DONE (03fd74d2): the final statement; audit AUDIT-LG00-STMT-1 PASS WITH CHANGES; LG00-SPLIT (9ec65616:
  `Model.lean`, owner LG00-PHYS from then on; theorem-only `Main.lean`) and LG00-WINDOW (cc1c89d5: the eq. (51)
  window on the same witness, `lg00TorusWith`, `lg00_certifiedTorus_iff := Iff.rfl`) DONE.
- (d) disp at L = 20: route A refined needs disp ≥ 1.36·10⁻¹² (coefficient 1.68·10⁵ × err); the L = 20 data use
  disp = 10⁻¹⁰ (`LG00_DISP=1/10000000000` in `lg00_emit_cert.py`): |s∞/s − 1| ≤ 2.4·10⁻¹², inside `Γ′`.
- (2) splits, probed at L = 8:
  - Gram: DONE (`lg00_checkGram`, standard axioms). Unpacked 124 modules 423 s; packed 8 modules, 22–40 s each,
    ≤ 3.0 GB.
  - torsion stages: emitted, mirror-checked; kernel probe running (all modules so far pass, ~35 s, ≤ 2.8 GB).
  - chains (`lg00_emit_chain2.py`): product segments with parts (`segOk_of_partsSegOk`), X segments (residuals,
    radius, one-op check), Q/I segments, regular segments, the plan in chunks (`planOk_of_parts`), sub-assemblies,
    `lg00SegsAll<Tag>`, `lg00Compose<Tag>`. Probed at L = 8 (cfgLow): X pieces, P parts, regular segments pass
    (≤ 3.6 GB); Q/I and the plan chunks being re-probed after two fixes (below).
  - final pieces (`lg00_emit_final.py`): static, embedding, invariance rows, energy, the invariance/energy
    templates, the torsion close (`lg00TMs_eq`, `lg00TorsionModels`, `lg00_checkTorsion`), the four frames, the
    claim parts, the route witness `lg00RW` (checked by SO's exact refinedCore mirror before emission), refinedCore
    in six parts, `lg00_check`. Built only at L = 20 (the refined route does not pass at L = 8).
- (3) L = 20 state generated (`gen_L20/state.pkl`, 745 s, err 8.1·10⁻¹⁸, all landed checks pass); the L = 20 data
  emit (289 files, 34 MB). The jet modules do not import `Format`, so the jet bridge is not rebuilt; the domain is
  unchanged, so the ball checkpoints are reused.
- (4) THE L = 20 RUN STARTED (2026-10-31): `Format.lgP = 128`; generated modules from `gen_L20/state.pkl`
  (data with `LG00_DISP=1/10000000000`; chains at 40 000 calls and ≤ 150 operations per segment; stages; final);
  3236 modules in topological order (`list_modules.py`), estimated 37 100 kernel-s for chains and stages plus
  data elaboration; `run_shards.py LOGDIR 5900M 2 LIST` (cap 5900 MiB = 6.19 GB per Lean process, two shards,
  disk ≥ 30 GB and user cgroup < 22 GB gates, private outputs deleted). Ledger and logs:
  `$SCRATCH/run20/{ledger.tsv,run.out,<module>.log}` (`$SCRATCH` = this session's scratchpad). A rerun of the same
  command skips the modules already passed. The L = 8 validation of every split passed (chain T257–T280 incl. the
  plan chunks; torsion 64/64, 2311 s, ≤ 3.08 GB; Gram 8/8).
- Run history (ledgers `$SCRATCH/run20{,b,c,d,e}/ledger.tsv`, notes `run20e/NOTES.txt`): run20 → run20e, each a
  rerun after fixes (passed modules skipped; passed generated modules are frozen by `LG00_FROZEN` so re-emission
  keeps them byte-identical). Current list `run20e/list.txt`, 5183 modules; at 2026-10-31 ~19:40 3743 rows passed,
  Low family in progress (Low modules moved to the front of the list; ready modules are taken in list order).
- EXCEPTION (orchestrator-approved): `Low.T1898` (regular segment 1156 of cfgLow, alone 6.83 GB charged in a probe,
  not cheaply splittable) built ALONE under a 7150 MiB charged cap (charged 6.39 GB, RSS 7.60 GB, 31 s); every
  other module at 5900 MiB, ≤ 2 at a time.
- After the run: `lg00_emit_main.py --final` writes the proved `Main.lean` (conjunct 1 `lg00_ham_identity`
  from LG00-PHYS, merged at 75930ab8; conjunct 2 `checkTorusCertificateV2_sound` + `lg00_freqEncloses` +
  `lg00_diophantine` + `lg00_window`) and `PhysicalTorus.lean` (`lg00_physical_torus :=
  lg00_physical_orbits lg00_kamTorus`).
- The segment check walks the whole program per operation in the landed `segPrefixOk`: `Kernel/SegFast.lean`
  (`segOk_eq_fast`) reads the segment's own list; segments are cut at 150 operations.

### Fixes and design signals in T1

- Stage data in one packer put definitions in modules that did not import their parts: leaves (term lists) now go
  to independent modules `V<i>`, composites to chained `D<i>`.
- At L = 20 the composites import ~280 leaf modules and overflowed the line cap: packers now route more than 40
  leaf imports through one aggregator module (`Data.Leaves`, `<Tag>.LAll`, `<Tag>.VAll`).
- A wrapped `by decide` / `+kernel` across lines ends the tactic block: `LL.wrap` keeps `by decide +kernel` on one
  line; the `sqrt`/`inv` steps use `composeStep_sqrt_of`/`composeStep_inv_of` (no `have` in a wrapped term).
- The plan scans are memory-bound (about 5 kB of kernel memory per segment test: one 2-chunk module was killed at
  7.5 GB): chunks are now cut at 250 000 segment tests.
- Regular-segment cost estimates count only live and fallible slots.
- `decide +kernel` blocks in one declaration share its 200 000 heartbeats (Full.T16 etc. timed out): every heavy
  decide is its own theorem.
- Kernel memory accumulates across the declarations of a module (~80 MB per kernel second at L = 20) and a regular
  segment's memory grows with its program position (~2.4 GB at the start, ~5.3 GB past slot 7000): the packer
  weighs memory as well as time, product shards are single-group, segments past slot 6000 are singletons.
- Assembly theorem names clashed with the K0 definitions (`lg00SegsFull_k`): renamed `lg00SegsOk<Tag>_<q>`.
- The runner's memory gate reads `memory.stat` anon + shmem (not `memory.current`, which counts file cache).
- `run_shards.py` deletes only `.setup.json`: deleting `.c` files makes lake rebuild the dependency chain.

### The product memo (Kernel/PartMemo.lean, Kernel/DecodeChunks.lean)

A packed product `CertModel.mul W cfg key A B` is proved in pieces, each its own kernel run:
- **shard groups** (`groupOk`, as in the pilot);
- **decode chunks** (`chunkOk`): for real part `q` and the product slots `[lo, lo + len)`, the nonzero target
  terms, the remainder numerator at the degree bound `D`, and `slotDeg i ≤ D` for every slot of the chunk;
- **head** (`partHeadOk`): precision, nonempty factors, slotted keys, the prefix of the sparse check, the
  product length, and one slot of degree exactly `D` (so `D = maxSlotDeg` with no full pass: `maxSlotDeg_eq`);
- **part** (`realPart_of_chunks`, no kernel run) and **product** (`mul_eq_of_parts`: the rest of the landed
  `CertModel.mul` from the four parts, one kernel run). `segOk_of_partsSegOk` is the same for a one-op product
  segment of a chain.
At L = 8 a `B G` product (prodLen 3717) costs: group 6.4 s / 2.95 GB, chunks (1500 slots) 3.3–4.4 s / ≤ 2.25 GB,
head 3.7 s / 2.06 GB, part 1.7 s, product 5.3 s / 1.8 GB (user time, max RSS; about 1.5 GB and 1.7 s of each is
the import baseline). The unchunked decode was 9.9 s / 3.4 GB and grows with the dense product length, which is
2–3× larger at L = 18–20 (chain products up to 11 000 slots): hence the chunks.

**Packing.** Several kernel runs in one module cost the peak of the largest, not the sum: 8 chunk/head proofs in one
file took 18.3 s / 2.42 GB against 30 s and a 2.25 GB maximum separately. `lg00_emit_stage.py` packs pieces in
topological order into modules of ≤ `LG00_BIN` estimated kernel seconds (default 30).

### Stage assembly

- Gram (`Kernel/GramTwo.lean`): `gramEntryModel_two_eq` (an entry `G_ab` from its four products),
  `gramModels_two`, `gramBGModel_two_eq` (an entry of `B G` from its two products), `gramCheck_two_of`
  (through the landed `gramModels_eq_of_entries`, `gramDefectRows_eq_of_entries`, `gramCheck_eq_of_rows`).
- Torsion (`Kernel/StageTwo.lean`): `matMulEntry_eq_of_list` (an entry of a stage from its products), the landed
  `modelMatMul_eq_of_entries` per stage; the ten stages `[4,0]..[4,9]` with the landed shapes of
  `torsionModels_eq_of_stages`. The jet slots read by the torsion (`lg00TMs`) are re-emitted from the `cfgLow`
  ledger; their equality with the chain's result closes the stage assembly.


## LG00-CERT-PILOT

### Verdict

**Budget gate: PASS.** The projected total for T′ is about **26 CPU-h** (range 13–40), under 80. This is route A
refined with classical sites, at **L = 20**:
- err = **8.1·10⁻¹⁸** measured on the fixed torus, against the route-A threshold 7.9·10⁻¹⁶, a 2.0-order margin;
- the sharp route would need L ≈ 36 and roughly 5× the cost.

Every measured theorem stays ≤ 6.1 GB charged. The heaviest is the one-time jet bridge at 6.07 GB, right at the
guideline: it has no split, since every slice of it forces the whole compile.

The full run has **not** started. Before it can:
- the Gram/torsion stage split, the product-segment split at L = 20 and the witness memo must be written (listed
  under "Still to split");
- the L = 20 data must be generated at `CertFixed 128`.

A key finding along the way: an L-independent err floor (2.5·10⁻¹⁴), caused by a Hermitian defect in LG00-PREP's
torus data, is found and fixed (next sections). Without that fix route A was infeasible.

### Route and threshold

- **Route: route A refined with classical sites** (`routeARefined`, witness
  `Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr w))))` of `routeV2All`). Exact thresholds on the generator's own
  parameters (`scripts/sjs/lg00cert/lg00_route.py`, SO's exact mirror `v2_q.py`/`v2_r2.py` read-only):

  | Branch | log₁₀ threshold |
  |---|---:|
  | sharp (landed) | −32.04 |
  | route A frozen | −27.98 |
  | **route A refined, classical sites** (measured claim dh 82.7, dx 249, d2x 5170, d2h 559, bL 1.37, bN 1.21, bNt 1.45, bT 118) | **−15.10** |

- The refined route's extra kernel work is small once the base stages are memoized: `checkHamClaim` is the same
  disc pass as `checkHamBounds` (proved below), `checkFrameT` reuses the torsion models, `checkFrameN` is torsion's
  `[4,0]` stage, `checkFrameL` corner sums, `refinedCore` rational arithmetic.

### The err floor and its cure

**Finding (a data defect of LG00-PREP's torus, now fixed).** The invariance error had an L-independent floor:
err = 2.5·10⁻¹⁴ at L = 18, 21 and 36, at 128 and 192 bits, in both forms, at N = 256 and 512. That floor alone
would have defeated route A (threshold 7.9·10⁻¹⁶).
- **Diagnosis.** The certified radius of the character witnesses (2–6·10⁻¹⁴, amplified into the derivative
  slots) came from their ODE residual. That residual is genuine: the witnesses deviate from exp(ik·u_emb) by about
  10⁻¹⁷ pointwise, while the phase g is exact to 10⁻⁹⁰.
- **Cause.** The torus's U coefficients were Hermitian only to 7·10⁻¹⁸ (1.3·10⁻¹⁶ relative). The double-precision
  Newton corrections are Hermitian only to rounding, and `symmetrize()` imposed "U imaginary, V real" but not
  U₋ₖ = conj Uₖ.
  - The multiprecision solver sees only the real part on its grid, i.e. the coefficients (Uₖ + conj U₋ₖ)/2, so its
    torus (residual 7·10⁻⁶⁰) is the symmetrized one.
  - The certificate's embedding takes Uₖ for k > 0 and conjugates them, so it described a slightly different torus.
- **Cure.** Hermitian averaging of the stored coefficients, exact in integers (`hermitian_half` in
  `lg00_hptorus.py`, now part of `symmetrize()`; the existing tori were averaged into `lg00_hptorus_sqrt_N*h.pkl`).
  It recovers the solver's own torus with no new Newton step.
- **Effect.** At L = 18 the radii fall from 1.7·10⁻¹⁴ to 4·10⁻²⁰. err becomes the true truncation residual,
  **7.2·10⁻¹⁶**, limited by angle-row modes such as (1, −19); the action rows are at 10⁻¹⁷–10⁻¹⁸.
- **The route-A exact final test** (`refinedCore`, with the caps, classical sites and displacement of
  `v2_q.py`/`v2_r2.py`) passes at err = 7.2·10⁻¹⁶ (X* = 1.15·10⁻⁷ against a maximum of 1.21·10⁻⁷, too tight) and
  at 3·10⁻¹⁷ (comfortable). The full run therefore uses L ≈ 20 (below).
- **L = 20 dry run on the fixed torus** (`CertFixed 128`, witnesses at L + 4, cutoffs 48 / 24,
  `scripts/sjs/lg00/results/lg00_dryrun_sqrt_L20.json`):
  - support 683; all seven landed sub-checks pass;
  - err = **8.1·10⁻¹⁸** (rows 1.0·10⁻¹⁸, 8.1·10⁻¹⁸, 1.1·10⁻¹⁹, 9.2·10⁻²⁰), energy 3·10⁻²¹;
  - Gram margin 6.4·10⁻¹¹ on δ; torsion δ_T = 6.8·10⁻⁴ with margin 1.2·10⁻³;
  - the refined claim is unchanged from L = 8.
  `CertFixed 96` is too coarse at L ≥ 21: the `cfgFull` packed-product rounding budget 10^−(L+12) falls below 2⁻⁹⁶.
- **L = 21 on the fixed torus** (same settings, support 747): all seven landed sub-checks pass, err = 1.1·10⁻¹⁸.
  So err falls by about 0.85 orders per digit (L = 18 → 20 → 21: 7.2·10⁻¹⁶, 8.1·10⁻¹⁸, 1.1·10⁻¹⁸).
- **Erratum for LG00-PREP** (my own material): every dry run there was floor-limited at 2.5·10⁻¹⁴ from L = 18 on.
  The "truncation table" of `docs/explorations/lg00-prep.md` §3 predicted 7·10⁻¹⁶ at L = 18, which the fixed torus
  now confirms. The sharp-route margin at L = 36 claimed there was never observable through the floor.

### What the pilot built and proved (L = 8 data, `CertFixed 96`)

All theorems by `decide +kernel` (no heartbeat or recursion option), each Lean process alone in a capped scope
(`scripts/sjs/lg00cert/run_probe.sh`: `systemd-run --scope -p MemoryMax=6G`, `LEAN_NUM_THREADS=1`, cgroup peak sampled).

- **Data** (`KAM/LG00Cert/Data`, 70 modules, 7.8 MB of source): `lg00Cert : TorusCertificate 2 LGF` with the
  Hamiltonian (11) in the certificate's chart through the landed `sqrt` node (`KAM/LG00Cert/Ham.lean`), the
  embedding, 24 character, 2 square-root and 2 reciprocal witnesses, Gram and torsion inverses, both advice books.
- **Jet bridge** `lg00Ham_jet : lg00Ham.jet = lg00Jet` (7 816 operations): **proved**. The mirror's jet with my
  `sqrt` node (`scripts/sjs/lg00/lg00_sqrtmirror.py`) equals the landed compiler's.
- **`checkHamBounds lg00Cert = true`: proved** (`KAM/LG00Cert/Balls/HamBounds.lean`). The 7 816-op disc pass is
  checked in 40 chunks against exact checkpoints computed by Lean's own compiled evaluation
  (`scripts/sjs/lg00cert/BallsDump.lean`), through my lemmas `ballsRev_append`, `ballsRev_of_chunkOk`
  (`KAM/LG00Cert/Kernel/BallSplit.lean`); the bound sums are split into 8 parts (`hamBoundsOk_of_parts`).
- **Compose chains**: plans, ledgers and checkpoints for `cfgFull` (310 segments) and `cfgLow` (593 segments);
  `planOk` and the wanted checks pass; representative segments of every kind pass (table below).
- **Packed products with memoized shards** (`KAM/LG00Cert/Kernel/ProductMemo.lean`, my lemmas over the landed
  `ProductSplit`): `groupOk` (one shard group per theorem, reading the advice itself), `polyProductMemo` and
  `polyProduct_eq_memo`, and the one-op product segment `segOk_of_prodSegOk`. The largest `cfgFull` product
  (505 × 480 terms) is **proved** this way.

### Measurements

| Kind (L = 8 unless noted) | User time | cgroup peak |
|---|---:|---:|
| jet bridge (L-independent) | 30.6 s | 6.07 GB |
| disc pass: one chunk of 200 ops (×40) | 2.6–3.2 s | ≤ 0.76 GB |
| disc pass: one bound part (×8) | 3–6 s | ≤ 1.9 GB |
| `checkStatic` / `checkEmbedding` | 2.4 s / 4.7 s | 0.56 / 1.0 GB |
| `planOk` cfgFull / cfgLow (older 7 500-proxy plan) | 7 s / 25 s | 1.6 / 4.7 GB |
| regular segment, 74 k backend calls / 93 k calls | 13.6 s / 27.8 s | 3.1 / 6.2 GB |
| product: one shard group (3 shards, 505 × 480) | 15.0 s | 3.4 GB |
| product: its one-op segment (memoized product: decode, truncation, ledger) | 22.8 s | 4.9 GB |
| character witness certified in one segment | 22.2 s | 4.2 GB |
| square-root / reciprocal witness segment | 11.3 s / 10.5 s | 2.7 / 2.5 GB |
| energy residual / one invariance row | 2.2 s / 3.2 s | 0.44 / 0.76 GB |
| `checkGram` monolithic | killed at 29 s | > 6 GB |
| data modules (7.8 MB source, batches of 6) | 181 s wall | ~1 GB each |

**Calibration.** The kernel costs 0.18–0.30 ms and 41–67 KB per backend call of the mirror (2–4× SO's lunar
calibration): the plan budget is 40 k calls per segment (≈ 10 s, ≤ 3.5 GB).

### Projection for T′

**Inputs.**
- The L = 18 census (`scripts/sjs/lg00cert/lg00_census.py`, live sets pruned): 88 M backend calls in the two
  chains, about 690 genuine products, about 1 850 shards, 4.9 M decode targets.
- Scaled to L = 20 (support 683 against 551): calls × 1.3, shards × 1.25, targets × 1.5.
- Costed at the pilot's measured rates (product and witness costs scaled from L = 8 by size).

| Item | Count at L = 20 | CPU-h |
|---|---:|---:|
| regular segments (115 M calls, 40 k each) | ≈ 2 900 × 10 s, plus 2 s fixed each | 9.6 |
| product shard groups (≈ 2 300 shards, 3 per group) | ≈ 770 × 20 s | 4.3 |
| product segments (decode, truncation, ledger; split in two) | ≈ 690 × 35 s | 6.7 |
| witness certifications, memoized (24 per chain) | 48 × 60 s | 0.8 |
| Gram/torsion stages, `planOk` parts | ≈ 80 theorems | 0.3 |
| jet bridge, two disc passes (`checkHamBounds`, `checkHamClaim`), static, embedding, 4 rows, energy, frames, `refinedCore`, assembly | — | 0.3 |
| literal elaboration (≈ 125 MB of source) and module overhead (≈ 1 500 data modules) | — | 3.6 |
| **total** | | **≈ 26 (13–40)** |

- **Wall time:** about 12–14 h, with at most two kernel shards at once and data modules built six at a time.
- **Disk:** about 125 MB of source and about 1 GB of oleans. Per-module `setup.json`/IR metadata (≈ 1.7 MB each,
  about 10 GB over 6 000 modules) is deleted after each shard is checked, which keeps the total under the 20 GB rule.

### Design signals met and settled

- **Generated data must be `noncomputable`**: computable data definitions were compiled to C (a 15 MB `.c` file and a
  17 MB private olean per 130 KB data module; 2.2 GB for the first L = 8 data). Now about 8× the source.
- **Integer literals elaborate ten times faster as natural numbers**: every generated integer is zigzag-coded and
  decoded by the kernel (`dz`, `KAM/LG00Cert/Format.lean`); long rationals as base-10⁹⁰ digit lists (`qb`).
- **The disc pass must be split** (killed at 7.5 GB in one theorem); so must `hamBoundsOk`'s reads (≈100 lookups
  into a 7 816-ball list).
- **Regular segments**: a budget by backend calls (40 k), not by terms; `cfgLow`'s degree conversions cost more per
  op.
- **Literal volume** (orchestrator's question): every generated module is ≤ 1 400 lines of ≤ 100 characters
  (≈ 100–150 KB; no file near 50 MB). L = 8: 36 MB of source (data 7.8, ledgers 26, balls 2); its build outputs
  0.75 GB (0.3 GB oleans, the rest `setup.json` import metadata, deletable per shard after checking).
- **Still to split before the full run**: Gram and torsion stages (landed `Stage.lean` lemmas plus my product memo
  for `CertModel.mul`), product segments at L ≈ 18–21 (memoize `remainderBound`/decode per part), witness
  certification (memoize its two residual products like a product), `planOk` of `cfgLow` (conjunct split).

### Uncertainties

- The projection extrapolates L = 8 kernel costs with the census's growth to the target L; shard costs at larger
  block lengths are the least certain item (±50 %).
- The Gram/torsion stages, frames, `checkHamClaim`, `refinedCore` and the final assembly were not run.

## Files (pilot)

- Lean: `KAM/LG00Cert/{Format,FormatQ,Ham,Jet,JetOps*,Coeffs*}.lean`, `Kernel/{BallSplit,Bridges,ProductMemo,
  Ranges}.lean`, `Pilot/*.lean`; generated `Data/`, `Balls/`, `Full/`, `Low/`.
- Python: `scripts/sjs/lg00cert/` (`lg00_cert_gen.py`, `lg00_emit_{jet,data,cert,chain,chains,oneop,balls}.py`,
  `lg00_chain.py`, `lg00_prune.py`, `lg00_route.py`, `lg00_census.py`, `lg00_lean.py`, `BallsDump.lean`,
  `run_probe.sh`, `build_batches.sh`), probe logs in `scripts/sjs/lg00cert/pilot/`; `scripts/sjs/lg00/lg00_gen.py`
  (precision and witness digits from the environment, the refined claim, the run's objects) and
  `lg00_hptorus.py` (Hermitian symmetrization).
