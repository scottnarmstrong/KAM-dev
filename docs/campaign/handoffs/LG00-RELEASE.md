# LG00-RELEASE handoff: one self-contained Lake package for LG00's result on the packed route

Orchestrator's request (2026-11-01 ~23:00 UTC, after kamx-conf's FINAL OK `ec47bc7b`): one self-contained opt-in Lake
package that rebuilds the whole LG00 result from source with Lake, instead of today's overlay of oleans from four
worktrees (`v2-packed-gen-int/.lake/lg00p`, `v2-packed-gen/.lake/lg00-packed`, `v2-packed-cons/.lake/v2-packed-bridge`,
`lg00-app`); the held F3 docstring fix; a from-scratch build with a ledger; the axioms of `lg00_confinement`; a file
manifest. Worker kamx-pk-gen (with kamx-conf). Branch `lg00-release` (local, never pushed), worktree
`/home/scott/KAM-dev-worktrees/lg00-release`; `lg00-app` itself is not written.

Status (2026-11-02 11:20 UTC): **the option-B release BUILT** on branch `lg00-release-b` (below); the B′ release
(baseline) BUILT on `lg00-release`. Next: the public repository (prepared in `/home/scott/LG00-confinement`, no
commit; its from-scratch build check in a fresh clone).

## The public repository (owner decision 6): prepared, `/home/scott/LG00-confinement` (no commit)

- **Sync** (`scripts/release/sync_public.py DEST`): an allowlist (the release's and the audit's closures, the two
  roots, and the furniture in `scripts/release/public/`: `README.md`, `LICENSE` (Apache 2.0, as `KAM-dev`),
  `CITATION.cff`, `docs/STATEMENT.md`, `docs/ERRATA-AND-DEVIATIONS.md`, `scripts/Axioms.lean`,
  `scripts/AxiomsAudit.lean`), a public `lakefile.lean` (`package «lg00-confinement»`, `require kam from git
  "https://github.com/scottnarmstrong/KAM-dev.git" @ "617c5ddb0b3a…"`, libraries `LG00` (default), `LG00Chains`
  (`Elab.async false`), `LG00Audit`), a `lake-manifest.json` with `kam` pinned and the inherited Mathlib stack, the
  `lean-toolchain`. `git init` only: the release commit waits for the author's sign-off.
- **The pin.** `KAM-dev` is public (`gh repo view`: `isPrivate: false`). Its commit `617c5ddb0` (the landing of
  `v2-packed-land`, on `main`) carries, byte for byte, the 432 core modules the package imports, the toolchain and the
  manifest of this release (checked against `main` `a3ca3c887` too: identical).
- **Scrub and lint.** Comments and docstrings only (the text outside comments is asserted unchanged, file by file):
  internal task names, workers, private paths, internal documents and audit identifiers are rewritten or removed
  (rules in the script), over-long comment lines reflowed. The lint (forbidden references anywhere in the tree;
  comment lines ≤ 100) reports 0. Every `.lean` file is a module; no `sorry`, `admit`, `axiom`, `native_decide`,
  `set_option`. The README's and `docs/STATEMENT.md`'s Lean blocks are verbatim substrings of their sources, each
  followed by `:=`.
- **Size.** 1,335 Lean files, 740 MB (the chains' ledgers ≈ 664 MB of hex literals).
- **Defaults taken, for the orchestrator's ruling:** the generated sources are committed as Lean files (not an
  archive); the generator scripts are not shipped yet (they reference the campaign's tooling and inputs: a scrubbed
  `generator/` with the small JSON inputs is the proposal); `LG00Audit` ships, opt-in; the package is
  `lg00-confinement`.
- **Fresh-clone build check: RESUMED 11:47 UTC** after the orchestrator enabled linger for `scott` (`/run/user/1004`
  back; `scott` in `/var/lib/systemd/linger/`). It had been **blocked at 11:26 UTC** (environment): user `scott`'s systemd user manager stopped (no
  login session left; lingering not enabled: `/var/lib/systemd/linger/` lists only `jaume`, `zulip`), so
  `/run/user/1004` and `user-1004.slice` are gone and `systemd-run --user` (the 4G scopes of every Lean process) fails
  ("Failed to connect to bus"). The check had built 85 modules (step 1 and `LG00.JetBridge`, 6.08 GB, 26.5 s, from
  `KAM-dev`'s GitHub source) and its first step-3 modules failed without running (empty logs); stopped by PID
  (exit 143). To resume: an administrator runs `loginctl enable-linger scott` (or Scott opens a login session), then
  `export XDG_RUNTIME_DIR=/run/user/1004 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus` and rerun
  `bash ~/kam-data/lg00-repo-check/clone_build.sh` (the failed rows are retried; passed modules skipped).
- **Fresh-clone build check** (`~/kam-data/lg00-repo-check/`): the synced tree in a scratch repository with
  a provisional commit (`src/`, "scratch: fresh-clone build check (not the release commit)"), cloned (`clone/`);
  `lake exe cache get` (Mathlib from its cache; `KAM-dev` cloned from GitHub at `617c5ddb`); then every module built
  from source, the needed `KAM-dev` modules included, one Lean process at a time (`clone_build.sh`:
  `run_packed.py --fresh --src-root …/kam --local KAM`; `LG00.JetBridge` alone at 7152M), started 11:18 UTC; ledger
  `~/kam-data/lg00-repo-check/build/`. Then `lake env lean scripts/Axioms.lean` in the clone and the build figures
  into the README (`BUILD_FIGURES`). Resume: rerun `bash ~/kam-data/lg00-repo-check/clone_build.sh` (export
  `XDG_RUNTIME_DIR=/run/user/1004` and `DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1004/bus` after a reboot).

## The option-B release: BUILT (2026-11-02 11:15 UTC; branch `lg00-release-b`, worktree
`/home/scott/KAM-dev-worktrees/lg00-release-b`)

The owner's decisions 1–3 applied to the B′ release (`scripts/release/gen_lg00_release.py`, steps `advicefree`,
`chains` (grouped), `conf` (v2), `emit`, `audit`, `closure`, `manifest`):
- **advice-free certificates:** `LG00.<T>.Data.Cert` = `prod_cert_gen.cert_text` of LG00's audited certificate at the
  prefix `LG00` (byte-identical to kamx-packed's copy up to the prefix, checked); it imports only `DCoeffs`, `Ham`,
  `W8`, `E0`; witnesses empty, the advice of `cfgLow`/`cfgFull` `[]`. The audited certificate is kept, opt-in, as
  `LG00Audit.<T>.CertAudited` (namespace `LG00.<T>.Audited`);
- **the v2 statement:** kamx-conf's `Theorem1` (`lg00-conf2` `05fb31f4` with the release's three edits; the
  generator asserts sha256 `5a082358…`, kamx-conf's release file);
- **grouped chains:** kamx-packed's `jet_prod_gen.py` (`v2-packed-group` `97c5f236`, merged) with `--prefix=LG00
  --modroot=LG00Chains`, Full `--seg-io=13 --led-nodes=40 --group=8`, Low `--seg-io=40 --led-nodes=40 --group=8
  --group-alone=64,71`; the library `LG00Chains` has `leanOptions := lg00LeanOptions.push ⟨`Elab.async, false⟩` in the
  package's lakefile (no `set_option`, nothing in the core). Text check against B′'s ungrouped chains (receipt
  `group_check.json`): all 77 + 175 block theorems of both tori identical; T″'s book, ledgers, `Data`, `ChainCert`
  byte-identical and its chain body identical; T′'s ledgers put the wanted nodes first and its chain cuts the block
  list into chunks (the current emitter, as T″'s; T′'s ungrouped chain predates both changes).

**Build** (`lake build` per module through `run_packed.py`, one Lean process at a time, 4 GB; ledger
`docs/campaign/studies/LG00-RELEASE-B/build_ledger.tsv`): incremental on B′'s builds (seeded by hardlinks, traces
privatized), pass A 08:40–09:12 (the modules not waiting on the chains), pass B 09:12–11:11 (the chains and the
rest), the audit 11:12–11:13. **784 of 784 modules pass (the default target `LG00`), and 1,332 of 1,332 with
`LG00Audit`; 0 failed; 515 built (7,141 CPU-s), 818 found up to date by Lake; largest charge 3.71 GB
(`LG00Chains.TP.Jet.Low.G10`, block 71 alone); `LG00.JetBridge` not rebuilt (unchanged).** No module built inside
another's build. Every confinement module kamx-conf flagged rebuilt on the advice-free certificates
(`Final.BoxCheck` 3.1 s, `Final.Common` 1.7 s, `TP`/`TPP` `Final.Conf` 10.1/10.2 s, `Final.Static` 2.2/2.3 s).

From scratch (each module at the cost of the run that built it last): **the release 784 modules, 8,934 CPU-s (2.48
CPU-h)** against B′'s 1,761 modules, 19,356 CPU-s (5.38 CPU-h): ×0.46; with the audit 1,332 modules, 18,036 CPU-s.
`lake build --no-build LG00 LG00Audit`: `All targets up-to-date (5031 jobs)`. The manifest regenerated after the
build: every row unchanged.

`#print axioms` (receipt `AxRB.out`): `LG00.Confinement.lg00_confinement` (v2), `LG00.TP.lg00_kamTorus`,
`LG00.TPP.lg00_kamTorus`, `LG00.<T>.lg00_kamTorusStatement_packed`, `LG00.TPP.lg00_hamBounds_packed`,
`LG00.Confinement.lg00_confinement_audited`, `LG00.<T>.lg00_kamTorus_audited`, `LG00Audit.TP.cfgLow_eq`,
`LG00Audit.TPP.wit_eq`: each `[propext, Classical.choice, Quot.sound]`.

**Statements unchanged in meaning** (the owner's condition): (1) `LG00Audit.<T>.Fields`: `rfl` on every field of the
release's `lg00Cert` against LG00's audited one (`params`, `ham`, `weightH`, `centre`, `radius`, `freqBox`, `emb`,
`weight`, `gramInv`, `torsInv`, `piEnc`, `expHalvings`, `expOrder`; `cfgFull`, `cfgLow` with their advice emptied;
`wit = ⟨[], [], [], []⟩`); (2) `LG00Audit.<T>.Statement`, `LG00Audit.Confinement`: `lg00_kamTorus`,
`lg00_kamTorusStatement` and `lg00_confinement` about LG00's audited certificates, from the release's theorems by
definitional unfolding; (3) the text of every statement is unchanged (`Main.lean` as committed; `Theorem1` is
kamx-conf's); (4) kamx-pk-cons' elaborated-type comparison: offered; kamx-pk-cons was not running after the reboot
(to be run, read only, when it is).

**Grouping, before/after per torus** (owner decision 3; B′'s ungrouped chains 1–2 Nov night against B's grouped
chains 2 Nov morning, same serial harness, different machine load):

| torus, chain | ungrouped (B′): modules | CPU-s | peak | grouped (B): modules | CPU-s | peak | raw ratio | blocks: CPU-s B′ → B | rest (same text class): B′ → B | blocks at equal load |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|
| T′ Low | 110 | 1373 | 3.72 GB | 45 | 842 | 3.71 GB | 0.61× | 670 → 443 | 702 → 399 (×0.57) | 1.16× |
| T′ Full | 197 | 2159 | 3.38 GB | 44 | 1560 | 3.42 GB | 0.72× | 1289 → 1015 | 870 → 545 (×0.63) | 1.26× |
| T″ Low | 110 | 1030 | 3.74 GB | 45 | 1156 | 3.70 GB | 1.12× | 645 → 551 | 385 → 605 (×1.57) | 0.54× |
| T″ Full | 197 | 1786 | 4.13 GB | 44 | 1575 | 3.38 GB | 0.88× | 1270 → 740 | 516 → 835 (×1.62) | 0.36× |
| **all four** | 614 | 6348 | | 178 | 5133 | | 0.81× | | | |

The raw ratios are confounded by the load: T″'s non-block modules are byte-identical in both builds and cost
×1.57–1.62 more in B's run; T′'s are not identical (reordered ledgers) and cost ×0.57–0.63 as much. Corrected by
those controls, T″'s grouped blocks run at 0.36–0.54× their singles, T′'s at 1.16–1.26× (the controls disagree in
direction, so single runs do not measure the grouping); the clean measure is kamx-packed's same-period A/B
(V2-PACKED-GROUP: blocks 0.53× for Full, 0.66× for Low). What the release gains for certain: 614 → 178 chain
modules, peaks ≤ 3.71 GB.

## The B′ release: BUILT (2026-11-02 08:33 UTC)

The from-scratch build (`scripts/release/build_lg00_release.sh`; 23:31–04:30 and 08:15–08:33 UTC, interrupted by the
reboot at the 04:30 deadline and resumed from the ledger): **1,761 of 1,761 modules, 0 failed, 19,356 CPU-s (5.38
CPU-h)**, one Lean process at a time. `LG00.JetBridge` 6.08 GB charged (alone at 7152M, the standing exception);
every other module ≤ 4.13 GB (`LG00.TPP.Jet.Full.B72`, the first module after the reboot, cold page cache; 4.13e9 <
4 GiB = 4.29e9 bytes); before the reboot ≤ 3.72 GB. One module rebuilt inside another's build: `LG00.TP.PK.Xfer`
(1.2 s, after the docstring re-emission; `extra.tsv`). `lake build --no-build LG00`: `All targets up-to-date (5458
jobs)`. The manifest regenerated after the build: every one of the 1,764 rows unchanged (only the header's commit).

`#print axioms` (`lake env lean AxR.lean`, 4 GB scope; receipt `docs/campaign/studies/LG00-RELEASE/AxR.out`): each of
`LG00.Confinement.lg00_confinement`, `LG00.TP.lg00_kamTorus`, `LG00.TPP.lg00_kamTorus`,
`LG00.TP.lg00_kamTorusStatement_packed`, `LG00.TPP.lg00_kamTorusStatement_packed`, `LG00.TPP.lg00_hamBounds_packed`
depends on `[propext, Classical.choice, Quot.sound]`.

| stage | modules | CPU-s | largest charge |
|---|---:|---:|---:|
| LG00's certificate data (advice, witnesses, …; both tori) | 549 | 9,109.7 | 1.11 GB |
| jet chains (both tori, Low + Full, ungrouped) | 614 | 6,347.7 | 4.13 GB |
| ball and disc passes (both tori, split `T38`) | 154 | 889.4 | 3.70 GB |
| chain-free final facts (sites, disc pass, static, embedding, frequency, confinement facts) | 101 | 961.5 | 3.05 GB |
| packed modules (both tori) | 228 | 1,395.3 | 2.84 GB |
| `Main`, `Packed` (both tori) | 4 | 17.7 | 0.54 GB |
| shared, box, confinement, root | 111 | 643.7 | 6.08 GB (`JetBridge`) |
| **total** | **1,761** | **19,356.0** | |

Receipts: `docs/campaign/studies/LG00-RELEASE/` (ledger, summary, extra, log, axioms).

## Owner decisions, 2 Nov 2026 (relayed by the orchestrator)

1. **The v2 confinement statement** (AUDIT-LG00-CONF-PACKED-1 C1/C2, design §7 Revision C: "Approve v2, replace"):
   kamx-conf's new `Theorem1.lean` (`lg00-conf2` `05fb31f4` plus the release's three edits; sha256 `5a082358…`) is
   THE `lg00_confinement`. It adds the Hamiltonian and energy conjuncts and the graph-over-angles property of both
   tori and quantifies the confinement over the angles; it reads `lg00Cert`'s `H` and `params` only.
2. **Advice-free certificates** (option B of the design table): the release's `lg00Cert` (T′, T″) drops the advice
   and witness fields, which no statement reads. Its text is `prod_cert_gen.cert_text` of LG00's audited certificate
   at prefix `LG00`, which equals kamx-packed's copy byte for byte up to `LG00P` → `LG00` (checked, both tori): the
   certificate the chains and the ported chain-free proofs were checked against. Statements unchanged in meaning:
   `rfl` on every field besides the advice and the witnesses, and the statements transferred to the audited
   certificate by definitional unfolding (an opt-in audit library), and kamx-pk-cons' type comparison.
3. **Grouped chains**: both tori's chains re-emitted with kamx-packed's `--group=8` (Low: `--group-alone=64,71`),
   `v2-packed-group` `97c5f236`, in a chain library `LG00Chains` whose Lake options add `Elab.async false` (never a
   `set_option`, never the core).
6. **A separate public repository** (proposed `scottnarmstrong/LG00-confinement`), prepared locally in
   `/home/scott/LG00-confinement` with fresh history after the option-B build; nothing created on GitHub.

## Design: the packed route at LG00's own constants (no copy, no bridge)

| option | what the package contains | cost |
|---|---|---|
| A: today's overlay as one package | LG00's certificate data (the confinement facts `Final.Static`, `Final.Conf` read it), and kamx-packed's copy of each certificate, the port of LG00's chain-free proof onto the copy (≈ 2 × 170 modules, ≈ 2 × 1,300 CPU-s) and kamx-pk-cons' bridge `LG00B` | two certificates per torus, the bridge |
| **B′: the packed route at LG00's own constants (chosen)** | LG00's certificate (unchanged text, advice and witnesses kept) and LG00's own chain-free proofs (as audited); kamx-packed's chains renamed `LG00P` → `LG00`; kamx-pk-gen's packed modules emitted at `LG00.<T>.PK` | ≈ 350 modules and ≈ 0.7 CPU-h less than A; no copy, no bridge |
| B: B′ with an advice-free `lg00Cert` | as B′ without LG00's advice and witness data | ≈ 2 × 3,400 CPU-s less again; but it changes `lg00Cert`'s definition (fields no statement reads): an owner/audit decision, not taken |

Why B′ is sound: kamx-packed's copy differs from LG00's certificate only in the advice of `cfgLow`/`cfgFull` and in
the witnesses (`diff` of the two `Data.Cert`s); no packed check reads either (`advice` and `c.wit` occur in
`KAM/CertificateSharp/Packed/` only on the landed-composition paths, which the jet route does not use); the chains
are stated at `lg00Cert`'s fields, not at a literal copy; every shared module the chains import (`Format*`,
`Coeffs*`, `Ham`, `Jet`, `JetOps*`, `JetBridge`) is LG00's own up to the renaming (asserted by the generator).
Probe (deleted after): kamx-packed's heaviest Low block (`B71`, 31 heavy steps) at LG00's real `lg00Cert`: built in
13.4 s user, 4.9 GB RSS under the 4 GB charge cap (kamx-packed's at the copy: 12.5 s, 4.7 GB).

## The package (`applications/lg00`, branch `lg00-release`)

- Core: `lg00-app` merged with `v2-packed-gen-int` (`22198b5a5`; the core then equals the integration branch's
  byte for byte: 0 diff lines in `KAM/`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`) and `v2-packed-gen`
  (`77fa51dcf`). The worktree's `.lake` is seeded from the integration worktree's build (`cp -al`, traces
  privatized with `kam-tools/privatize-traces.sh`, 10,544 + 72,435 files), so the core is not rebuilt.
- F3 (AUDIT-LG00-T2-STMT-1): `LG00/Model.lean` docstrings (`25d16c64b`): `s₀ = 1 + 10⁻⁶` the reference scalar,
  the certificate's own scalar `s₀ λ*`, the physical frequency `(s∞/s₀) ω₂`; the module doc names `Γ″` and the T2
  audit. Docstrings only.
- `scripts/release/gen_lg00_release.py` (steps `chains,splits,conf,mains,emit,closure,manifest`) writes:
  - kamx-packed's chains of both tori renamed (`LG00.<T>.Jet.{Low,Full}.*`, 614 modules, from
    `v2-packed/.lake/v2-packed-prod/pkg`);
  - the three 6 GB ball chunks (`LG00.{TP,TPP,Box}.Balls.T38`) split in two at their stored halves (`T38a`, `T38b`,
    and `T38` with the unchanged statement; `gen_port.split_ball_chunk`; measured 2.9 / 3.6 / 0.6 GB on the copies);
  - kamx-conf's four new modules from `lg00-conf2` `ec47bc7b` (`Confinement/Final/{BoxCheck,Common,Assembly}`,
    `Confinement/Theorem1`; `Theorem1` imports `LG00.TP.Packed`, `LG00.TPP.Packed` instead of the bridge and its
    docstring says so: kamx-conf's requested edit);
  - `LG00/<T>/Main.lean`: the committed statements of `lg00_kamTorus` (unchanged text) proved `:= pk_kamTorus`;
    `lg00_kamTorusStatement`, `conf_static`, `conf_hamBounds` unchanged; imports and the proof sentence of the
    docstring changed;
  - `LG00/<T>/Packed.lean`: `lg00_kamTorus_packed`, `lg00_kamTorusStatement_packed`, `lg00_certifiedTorus_packed`,
    `lg00_hamBounds_packed` with the types of kamx-pk-cons' bridge `LG00B.<T>.Main`, from LG00's own theorems;
  - kamx-pk-gen's packed modules at LG00's constants (`gen_packed.py --prefix LG00 --pk-root LG00.{T}.PK
    --ham-ported --asm-suffix ''`, 114 per torus, `LG00.PKFormat`);
  - the root `LG00.lean`: `LG00.Confinement.Theorem1`, `LG00.TP.Packed`, `LG00.TPP.Packed`;
  - the closure check (fails on any landed `Low`/`Full`/`Gram`/`Torsion` module or landed final stage, any
    `LG00P`/`LG00B`/`LG00Packed` module, `LG00.ConfCommon`): 1,761 modules, 859 of them generated LG00 modules
    copied from `lg00-app` (read only);
  - `RELEASE_MODULES.txt` (the closure) and `RELEASE_MANIFEST.tsv` (SHA-256, bytes, path of the 1,764 files the build
    reads in the package: 771.9 MB, of which kamx-packed's chain ledgers 695 MB).

| part of the closure | modules |
|---|---:|
| certificate data (T′ / T″) | 275 / 274 |
| ball and disc passes (T′ / T″, with the split) | 77 / 77 |
| chain-free final facts (T′ / T″: static, embedding, sharp sites, frequency, disc pass, confinement facts) | 49 / 49 |
| jet chains, Low + Full (T′ / T″) | 307 / 307 |
| packed modules `PK` (T′ / T″) | 114 / 114 |
| `Main`, `Packed` (both tori) | 4 |
| box (`LG00.Box`, with the split) | 67 |
| confinement | 18 |
| shared (formats, Hamiltonian, jet, jet bridge, model, window, frequency, …), physical, kernel | 21 + 6 + 2 |

Not in the release closure (tracked, the landed route's kernels): `LG00.FormatK`, `LG00.Kernel.{DecodeChunks,
GramTwo,PartMemo,PlanSplit,ProductMemo,Ranges,SegFast,StageTwo,WitMemo}`; generated and not copied: the landed
`Low`, `Full`, `Gram`, `Torsion` trees and final stages, `LG00.ConfCommon` (kamx-conf: killed at 4 GB; replaced by
`Final/BoxCheck`, `Final/Common`).

Generated sources are not committed (as on `lg00-app`: 772 MB); they are pinned by the manifest and archived in
`~/kam-data/lg00-release/generated_sources.tar.zst` (list: `generated_files.txt`).

## Independent check (kamx-pk-cons, read only, no Lean; `v2-packed-cons` `ac8109a7c`,
`docs/campaign/studies/V2-PACKED-CONS-RELEASE-CHECK/report.txt`, script `scripts/packed/cons_release_check.py`)

Of `lg00-release` `e5bdb5681`, all seven PASS: (1) the four theorems of each `Main.lean` are byte-identical in
statement to `lg00-app`'s committed files (same namespace and `open`; only imports, the proof sentence and the proofs
differ; no statement identifier declared twice; `lg00Cert` only in each tree's `Data.Cert`); (2) `Packed.lean` has every
theorem of `LG00B.<T>.Main` with identical type text (T′ adds `lg00_hamBounds_packed`); (3) `Theorem1` vs `ec47bc7b`:
statement unchanged, exactly the two imports and one docstring sentence differ; (4) the closure has no copy, bridge,
landed chain, landed final stage or `ConfCommon`; (5) `Jet/**` equals kamx-packed's 307 + 307 files up to the
renaming; (6) the three `T38` statements equal `lg00-app`'s; (7) the manifest's 1,764 SHA-256 and sizes match. After
the build: the elaborated type of `lg00_kamTorus` against run18's (kamx-pk-cons) and the axioms.

## AUDIT-LG00-CONF-PACKED-1 C3 (the packaging list), item by item

| C3 item | in `lg00-release` |
|---|---|
| the packed-route core modules only on `v2-packed-gen-int` | none left: the release's core closure is 432 `KAM.*` modules, all present on `main` `617c5ddb` (`v2-packed-land`); one differs, `KAM.CertificateSharp.Packed.JetCheck`, by a docstring re-wrap only (`main`'s lint fix); the release's core is the integration branch's, built |
| the `LG00P` copies (1,042 modules) and the bridge sources (untracked) | not needed: the release runs the packed route at LG00's own constants; its closure has no `LG00P`, `LG00B` or `LG00Packed` module (the generator's closure check; kamx-pk-cons' check (4)); kamx-packed's chains are included renamed `LG00.<T>.Jet.*` and the bridge's names are `LG00.<T>.Packed` |
| the 64 `LG00.Box.*` sources (untracked, in no manifest) | in the closure (67 with the split `T38a`, `T38b`), pinned in `RELEASE_MANIFEST.tsv`, archived in `~/kam-data/lg00-release/generated_sources.tar.zst` |
| the TP/TPP trees match the committed SHA-256 manifest | checked against `docs/campaign/studies/lg00-t2/generated_trees.sha256.tsv` (`d9aa4c509`, 10,473 entries): the release's 799 LG00 tree modules that it lists match byte for byte (size and SHA-256) except the 4 intended edits (`TP`/`TPP` `Balls.T38`, split; `TP`/`TPP` `Main`, proved by the packed route); the other 848 `LG00.TP*` modules of the release are new (`T38a`, `T38b`, the renamed chains, `PK`, `Packed`) |
| `lg00OmegaStarPP` missing from `lg00-conf2`'s `Model.lean` | the release's `Model.lean` is `lg00-app`'s (with F3), which defines `lg00OmegaStarPP` (line 161); from `lg00-conf2` (`ec47bc7b`) the release takes only `Confinement/Final/{BoxCheck,Common,Assembly}` and `Theorem1` (its 18 confinement files equal the release's except `Theorem1`, the intended edit) |
| solo builds for the > 4 GB modules | one: `LG00.JetBridge`, alone at 7152M while anon < 12 GB (built: 6.08 GB); the three 6 GB ball chunks are split (`TP`, `TPP`, `Box` `Balls.T38`: halves ≤ 3.63 GB); every other module so far ≤ 3.72 GB (`LG00.TP.Jet.Low.B71`) |

## The build

`scripts/release/build_lg00_release.sh LOGDIR` (driver `run_packed.py`: one `lake build <module>` at a time, imports
first, `systemd-run --user --scope -p MemoryMax=… -p MemorySwapMax=0`, `nice -n 5`, ledger, resumable; no start after
`RUN_DEADLINE`): `LG00.JetBridge`'s imports at 4 GB, `LG00.JetBridge` alone at 7152M while user anon < 12 GB (the
standing exception), then the root's closure at 4 GB. Ledger: `~/kam-data/lg00-release/build/ledger.tsv`; log
`~/kam-data/lg00-release/build.out`.

Expected cost (from the measured runs of the same modules): data ≈ 2 × 3,400, chains ≈ 4,170 + 3,940, packed
≈ 2 × 800, chain-free ≈ 2 × 700, balls and box ≈ 1,100 CPU-s: ≈ 5.3 CPU-h, plus ≈ 3 s of Lake per module.

## Resume after reboot (lemma.farm reboots 05:00 UTC Mon 2 Nov; `/tmp` is wiped)

**State.** The from-scratch build stopped cleanly at the 04:30 UTC deadline (`RUN_DEADLINE`: no module started after
it; the module in flight finished and wrote its olean before the harness exited, `STOP: deadline` then `EXIT` in
`~/kam-data/lg00-release/build.out`). Built modules: 1,637 of 1,761 (stopped 04:30:06 UTC, last `LG00.TPP.Jet.Full.B71`; 18,408 CPU-s; ledger
`~/kam-data/lg00-release/build/ledger.tsv`; every row exit 0). Left (124): T″'s Full chain from block 72 with
`Chain` and `ChainCert` (105), T″'s packed modules after it (13), 2 of T″'s `Final`, `LG00.TPP.Main`,
`LG00.TPP.Packed`, `LG00.Confinement.Theorem1`, the root `LG00`: ≈ 25 min. Everything built is under `/home` (the worktree's
`applications/lg00/.lake/build`, the core's `.lake` seeded from the integration worktree) and survives. Committed: the
package's tracked part, the generator, the driver, the manifest (`applications/lg00/RELEASE_MANIFEST.tsv`); the
generated sources (untracked, in the worktree) are also archived in `~/kam-data/lg00-release/generated_sources.tar.zst`.

**Next step: continue the build** with the same driver (one Lean process at a time; it skips every module whose
ledger row passed, Lake skips every built module, and `LG00.JetBridge` is not rebuilt). Do not use a bare
`lake build LG00`: Lake would run many Lean processes at once, uncapped.
```
cd /home/scott/KAM-dev-worktrees/lg00-release
grep '^anon ' /sys/fs/cgroup/user.slice/user-1004.slice/memory.stat     # < 20 GB before any Lean process
ls -la applications/lg00/.lake/packages      # must be the link -> ../../../.lake/packages (the driver checks it)
(echo "=== resume $(date -u +%H:%M:%S)"; bash scripts/release/build_lg00_release.sh \
  /home/scott/kam-data/lg00-release/build; echo "EXIT $?") >> /home/scott/kam-data/lg00-release/build.out 2>&1 &
```
(no `RUN_DEADLINE` after the reboot; set one, in epoch seconds, to stop starting modules at a time.) Progress:
`awk -F'\t' 'NF>=7 && $7=="0"' ~/kam-data/lg00-release/build/ledger.tsv | wc -l`; done when `build.out` ends with
`DONE: 1761 passed, 0 failed []` and `EXIT 0`.

**Then** (one Lean process, 4 GB): the axioms, the manifest check, `LG00-RELEASE BUILT <sha>`:
```
cd /home/scott/KAM-dev-worktrees/lg00-release/applications/lg00
lake build --no-build LG00                                              # All targets up-to-date
systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 nice -n 5 \
  lake env lean /home/scott/kam-data/lg00-release/AxR.lean             # lg00_confinement, both tori, the names
cd ../.. && python3 -I scripts/release/gen_lg00_release.py --step closure,manifest
git diff --stat -- applications/lg00/RELEASE_MANIFEST.tsv               # unchanged except the header's commit
```
Then tell kamx-conf (it re-reads its four files against `ec47bc7b`) and kamx-pk-cons (the elaborated type of
`lg00_kamTorus` against run18's, offered), and record the ledger totals (`run_packed.py --summary
~/kam-data/lg00-release/build`) in "The build".

## Deviations and notes

- 03:10 UTC, during the build: the docstrings of `LG00.<T>.PK.{Xfer,Asm.BaseJ,MainJ}` said "on the copy" (text written
  for kamx-packed's copies); `gen_packed.py` now words them for LG00's own constants (the copy routes re-emit
  byte-identical, checked) and the six modules were re-emitted (`058430e02`; manifest updated in exactly those six
  rows). `LG00.TP.PK.Xfer` had already been built from the old text, so Lake rebuilds it once inside its first
  importer's build: the harness records that in `extra.tsv`, not in the importer's row.
- kamx-conf's corrected closure of `Theorem1` (747 modules; 10 `LG00.TP.Final.*` reached through `Xfer`): all in the
  release closure.

- `LG00/<T>/Main.lean`: proofs and imports changed, statements unchanged (the release proves the audited theorems by
  the packed route); `LG00.lean` is now the release root (it imported every module, including the landed route).
- `Theorem1`: two import lines and one docstring sentence (kamx-conf's text).
- No change to any core file; no `set_option`, no `sorry`/`axiom`; the generated modules keep LG00's and kamx-packed's
  text up to the renaming; line lengths ≤ 100 in every file the generator writes.
