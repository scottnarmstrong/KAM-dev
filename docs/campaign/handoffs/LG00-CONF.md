# LG00-CONF handoff: the confinement theorem (LG00 Theorem 1 for the model (11))

Brief: `/home/scott/kam-tools/briefs/LG00-CONF.md`. Branch `lg00-conf` (from `lg00-cert` at `51e1b538`), worktree
`/home/scott/KAM-dev-worktrees/lg00-conf`. Local commits only; never pushed or merged. Design:
`docs/campaign/design/LG00-CONFINEMENT.md` (facts revision 2, after kamx-adapt's graph adapter).

## LG00-CONF-V2: Revision C adopted as THE theorem (2026-11-02, 08:35 UTC)

Owner decision (Scott, 2 Nov ~08:20 UTC) on AUDIT-LG00-CONF-PACKED-1 C1/C2: "Approve v2, replace".
`LG00.Confinement.lg00_confinement` now has the Revision C statement (design §7).

**Files (`lg00-conf2`):**
- `applications/lg00/LG00/Confinement/Theorem1.lean` (113 lines):
  - the helpers `bijective_angle_of_torusFacts` and `E0_eq_orbitEnergy`;
  - `lg00_confinement` with the new statement;
  - the module docstring rewritten for the new conclusion.
- `docs/campaign/design/LG00-CONFINEMENT.md`: §7 "Revision C (ADOPTED and implemented)"; Revision P marked
  superseded; §5 module table.
- `scripts/lg00conf/env.sh`: exports `XDG_RUNTIME_DIR` and `DBUS_SESSION_BUS_ADDRESS`. Without them,
  `systemd-run --user --scope` fails after a reboot.
- `scripts/lg00conf/lean1.sh`: deletes a module's log before its run, so that a scope that fails to start cannot
  leave an old `exit 0` behind.

**Approach.**
- **The old statement does not survive as a declaration.** Its proof, `lg00_confinement_of_tori` applied to the
  three packed-route theorems, is inlined as the first `obtain` of the new proof.
- **The new clauses are rebuilt from the same checks.** `TorusFacts` for each certificate comes from
  `torusFacts_of_checks` (TF1 from `lg00_kamTorusStatement_packed.1`, the rest from the `conf_*` checks). Their
  fields give:
  - TF1, `IsLG00Ham`;
  - TF2, the energy pin, rewritten to `(κ/ℓ) H₁₁(Table 3)` with `lg00H11_table3`;
  - the graph property, from `CertifiedTorusAt.isAngleGraph … |>.bijective`.
- **The `∀ θ₁ θ₂` clause** comes from the old `∃ θ₁ θ₂` clause and injectivity.
- **The helpers sit in `Theorem1.lean`,** not in `CertTorus`/`InitialPoint`. The 14 shared `LG00.Confinement`
  modules therefore stay byte-identical to `lg00-app`'s and `lg00-packed`'s, and the release changes one file only.

**Checks (2026-11-02 08:30 UTC, after the reboot):**
- **`scripts/lg00conf/build_final.sh`:** `FINAL OK`.
  - Reuse 67 + 1 compiled; overlay; 822 shared files identical.
  - Compile times: `TPP/Final/Conf` 11.0 s, `BoxCheck` 3.0 s, `Common` 1.2 s, `Assembly` 1.4 s, `Theorem1` 2.3 s
    (2.6 GB).
  - All processes ran under the 4 GB cap; the whole run took 25 s.
- **`#print axioms`:** `[propext, Classical.choice, Quot.sound]` for:
  - `LG00.Confinement.lg00_confinement`;
  - `LG00.TP.lg00_kamTorusStatement_packed`;
  - `LG00.TPP.lg00_kamTorusStatement_packed`;
  - `LG00.TPP.lg00_hamBounds_packed`.
- **Binders of `lg00_confinement`:** none.
- **Package options:** `Theorem1` also compiles under the LG00 package's options (`autoImplicit false`,
  `relaxedAutoImplicit false` and the five linters) with exit 0 and no messages.
- **`scripts/lint_sources.sh`:**
  - `check_lean_modules` PASS (3758 files);
  - `FROZEN-ANCHOR GUARD OK`;
  - the ABI step fails because this worktree has no `.olean` for
    `KAM.Frozen.Planetary.Theorems.FixedSunPlanetaryKAM`. That is a gap in the worktree's build files, unrelated
    to this change; I built no frozen modules.
- **Lean files:** at most 100 characters per line; no `sorry`, `axiom` or heartbeat options.

**Release (kamx-pk-gen, `lg00-release`):**
- **Port check:** the earlier port of `ec47bc7b` checks out. The three `Final/` files are identical, and
  `Theorem1` differs only in import lines 9–10 and docstring lines 23–24 (checked 08:33 UTC).
- **The release variant of the new `Theorem1.lean`:**
  `/home/scott/KAM-dev-worktrees/lg00-conf/.lake/conf-final/release/Theorem1.lean`, sha256 `5a0823589e0120a4…`.
  It is this commit's file with three lines changed:
  - lines 9–10: `public import LG00B.TP.Main`/`LG00B.TPP.Main` become `public import LG00.TP.Packed`/
    `LG00.TPP.Packed`;
  - line 28: `LG00's own certificates (kamx-pk-cons' bridge `LG00B`, from kamx-pk-gen's jet route):` becomes
    `LG00's own certificates (`LG00.TP.Packed`, `LG00.TPP.Packed`):`.
- **Nothing else changes in the release.** The proof uses only names that `Final/Assembly` already uses, plus
  shared `LG00.Confinement` and core lemmas.

**Deviations, errata:**
- None new. The module docstring of `LG00.Confinement.Main` (a shared module, left byte-identical) still describes
  the template (`lg00_confinement` "applies `lg00_confinement_assembly`"). That remains true of the proof's first
  step.

**Option B release confirmed (2026-11-02, 11:16 UTC; before the 11:26 user-manager outage):** kamx-pk-gen built the option-B release (advice-free
`lg00Cert`, grouped chains) on `lg00-release-b` at `b5627c209`: 784/784 modules, 0 failed. I checked it read-only
from `/home/scott/KAM-dev-worktrees/lg00-release-b`:
- `applications/lg00/LG00/Confinement/Theorem1.lean` equals `.lake/conf-final/release/Theorem1.lean` (`cmp`).
  The committed blob, the worktree file and the `RELEASE_MANIFEST.tsv` row (line 95) all have sha256
  `5a0823589e0120a4…`.
- `Final/{BoxCheck, Common, Assembly}.lean` at `b5627c209` are byte-identical to `ec47bc7b`.
- `lg00_confinement_audited` (opt-in `LG00Audit.Confinement`, kamx-pk-gen's file) is `lg00_confinement`'s
  statement with `LG00.T*.lg00Cert` renamed to `LG00.T*.Audited.lg00Cert`. Its proof is the term
  `lg00_confinement`. I checked the statements with `diff` after renaming: identical.
- `#print axioms`, my own run: plain `lean` v4.35.0 against the release's `.lake` builds (application package
  first, then core and packages), `systemd-run --user --scope -p MemoryMax=4G`, 2.4 s, exit 0. It printed
  `[propext, Classical.choice, Quot.sound]` for `lg00_confinement`, `lg00_confinement_audited`,
  `bijective_angle_of_torusFacts` and `E0_eq_orbitEnergy`.
- The release's generated sources are untracked in that worktree (1,281 files). This is by design (its handoff,
  "Generated sources are not committed"): `RELEASE_MANIFEST.tsv` pins them and
  `~/kam-data/lg00-release/generated_sources.tar.zst` archives them.

None of my files needed a change for option B.

**Resume notes (supersede the notes below):**
- **State:**
  - `lg00_confinement` has the Revision C statement and is built (`FINAL OK`). Nothing of mine is running.
  - The option-B release carries it, built and checked (above).
- **Next step:** a statement re-audit of the new theorem, if the orchestrator orders one.
- **Commands** (from `/home/scott/KAM-dev-worktrees/lg00-conf`):
  - `scripts/lg00conf/build_final.sh` (about 25 s; prints `FINAL OK`).
  - Check the release file:
    ```
    cmp .lake/conf-final/release/Theorem1.lean \
      /home/scott/KAM-dev-worktrees/lg00-release-b/applications/lg00/LG00/Confinement/Theorem1.lean
    ```

## AUDIT-LG00-CONF-PACKED-1 response (2026-11-02, 03:15 UTC)

The audit (`/home/scott/kam-tools/audits/AUDIT-LG00-CONF-PACKED-1.md`) returned PASS WITH CHANGES: the claim was
not refuted, the theorem has 0 binders, and its axioms are the standard three. `lg00_confinement` and all Lean on
`lg00-conf2` are unchanged. This commit is docs-only, plus the corrected closure list.

**C1, C2 (statement; need Scott's approval):**
- The successor statement `lg00_confinement_v2` is in the design doc, §7 "Revision C (PROPOSAL)", with its helpers
  and proof.
- It adds:
  - `IsLG00Ham` of both certificate Hamiltonians;
  - both `E₀ = (κ/ℓ) H₁₁(Table 3)`;
  - "each torus is a graph over the angles" (`Function.Bijective` of the angle map);
  - the order clause for every torus point over the orbit's angle (`∀ θ₁ θ₂`).
- The successor statement elaborates, and it is proved from `lg00_confinement` and lemmas already in its closure.
  - The run: one plain `lean` process in the `FINAL OK` environment, 4 GB cap. Exit 0, no messages, 2.5 s,
    2.6 GB.
  - Axioms: `[propext, Classical.choice, Quot.sound]`.
  - The scratch file is `.lake/conf-final/probe/LG00Probe/ConfV2.lean`, untracked. The design doc holds its text.
- Nothing is implemented until Scott decides.

**C3 (packaging):** the LG00-RELEASE package (kamx-pk-gen, `lg00-release`) addresses it. It needs no change from
me.

**C4 (provenance):**
- **Two `lg00-packed` build records name the removed worktree.** They are the Lake traces of
  `LG00.Confinement.Check.RealFourier` and `LG00.Confinement.Localize` in
  `v2-packed-gen/.lake/lg00-packed/.lake/build/lib/lean/LG00/Confinement/{Check/RealFourier,Localize}.trace`.
  - They were seeded from the old `lg00-conf2` worktree's build, and they name its sources:
    `/home/scott/KAM-dev-worktrees/lg00-conf2/applications/lg00/LG00/Confinement/{Check/RealFourier,Localize}.lean`
    and its `.lake` paths.
  - That worktree is gone. The branch `lg00-conf2` is now checked out at `/home/scott/KAM-dev-worktrees/lg00-conf`.
  - The two files there have the recorded source hashes (audit §4.2, Lake's hash functions). They are byte-identical
    to `lg00-app`'s (sha256 `3f7468bbb65091a0…`, `f94fb2599b5d7d8e…`, rechecked 03:05 UTC).
  - The artifacts are right; their provenance can be reconstructed only by hash.
- **The counts, in three senses:**
  - **`reuse.py`'s root set:** "341 of 343 reusable" (LG00-CONF-PACKED below) counts these.
  - **Import closure:** Lean's own module list for `Theorem1` (`importModules`) has 744 `LG00.*` modules:
    - 341 hardlinked from `lg00-app`, all of `reuse.py`'s;
    - 398 symlinked to `lg00-packed`;
    - 5 compiled in `$CF`.

    It also has 3 `LG00B` and 1,057 `LG00P` modules.
  - **Axiom walk:** the audit's 339 `lg00-app`, 394 `lg00-packed` and 5 compiled count the 738 `LG00.*` modules
    whose constants its walk reaches.
- **Correction to `scripts/lg00conf/theorem1_closure.txt`.**
  - It had 737 modules and missed 10 `LG00.TP.Final.*` modules: `HC_d1sum`, `HC_d2rows`, `HC_d2sum`,
    `HC_d3row0`–`HC_d3row3`, `HamClaim`, `SiteWits` and `Wit`.
  - `Theorem1` reaches them only through `LG00P.TP.PK.Xfer` (`public import LG00.TP.Final.HamClaim`), and my
    walk had stopped at `LG00P`.
  - Regenerated from Lean's module list (dependencies first): 747 modules. kamx-pk-gen is told.

**Resume after reboot (REBOOT CHECKPOINT 2026-11-02 04:05 UTC; supersedes the notes below):**
- **State:**
  - `lg00_confinement` is built (`FINAL OK`) and audited (PASS WITH CHANGES). No Lean change since `ec47bc7b`.
  - Nothing of mine runs, and nothing of mine is in `/tmp`. All my scratch is under `/home`:
    `/home/scott/KAM-dev-worktrees/lg00-conf/.lake/conf-final`, with `probe/LG00Probe/ConfV2.lean` and
    `probe/mods/` (the module-list script and its output).
  - **kamx-pk-gen's release build** (`lg00-release`):
    - status at 03:10 UTC: 999 modules built, no failures, serial; it resumes after the reboot;
    - its closure (`RELEASE_MODULES.txt`, 1,761 modules) already has the 10 modules missing from my old list;
    - it copies my 4 files from `ec47bc7b` itself.
- **Next steps (in this order, each only when its trigger arrives):**
  1. **Scott's decision on Revision C** (design §7):
     - if approved, add the two helpers and `lg00_confinement_v2` to `Theorem1.lean` exactly as §7 gives them, and
       rebuild with `scripts/lg00conf/build_final.sh`;
     - then send kamx-pk-gen the `Theorem1` diff, and ask the orchestrator for a statement re-audit.
  2. **kamx-pk-gen's port result or commit:** compare the 4 ported files with `ec47bc7b`. Only `Theorem1`'s
     import lines 9–10 (`LG00B.X.Main` → `LG00.X.Packed`) and docstring lines 23–24 may differ.
  3. Otherwise: wait. Start no Lean build unless asked.
- **Exact commands** (from `/home/scott/KAM-dev-worktrees/lg00-conf`, one Lean process at a time):
  - Re-confirm the final theorem (under 1 minute, under 2.5 GB; needs the bridge and the packed packages in
    place, paths in `scripts/lg00conf/env.sh`):
    ```
    scripts/lg00conf/build_final.sh
    ```
  - Re-run the Revision C probe (2.5 s, 2.6 GB):
    ```
    ( . scripts/lg00conf/env.sh; P=$CF/probe; systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
        env LEAN_NUM_THREADS=1 nice -n 5 $LEAN -R $P $P/LG00Probe/ConfV2.lean )
    ```
  - Check the release port:
    ```
    R=/home/scott/KAM-dev-worktrees/lg00-release/applications/lg00/LG00/Confinement
    for f in Final/BoxCheck Final/Common Final/Assembly Theorem1; do echo "== $f"
      diff <(git show ec47bc7b:applications/lg00/LG00/Confinement/$f.lean) $R/$f.lean; done
    ```

## LG00-RELEASE support (2026-11-01, 23:30 UTC; for kamx-pk-gen's `lg00-release`)

The audited branch is `lg00-conf2` at `ec47bc7b`; AUDIT-LG00-CONF-PACKED-1 runs on it. Its Lean stays as it is, and
this section is a docs-only addition. When asked, I port the confinement part into the release package.

**What the release needs from the confinement side** (sent to kamx-pk-gen):
- **Modules:** the 14 existing `LG00.Confinement.*` modules, byte-identical to `lg00-app`'s and `lg00-packed`'s,
  and the 4 new ones: `Final/{BoxCheck, Common, Assembly}` and `Theorem1`.
- **Import closure:** `Theorem1`'s full LG00 import closure, dependencies first, is in
  `scripts/lg00conf/theorem1_closure.txt`.
  - Corrected 2026-11-02 (see the audit response above): 747 modules, namely 362 `LG00.TP`, 276 `LG00.TPP`,
    65 box, 14 + 4 confinement, 23 shared LG00 modules and 3 bridge.
  - Outside LG00 it reaches only KAM, Mathlib and `LG00P.TP/TPP` (through the bridge).
- **Do not build `LG00/ConfCommon.lean`:** it is killed at 4 GB (erratum above). `conf_boxDeriv` and
  `conf_commonChecks` replace its two theorems.
- **Bridge names:** `Theorem1` imports `LG00B.TP.Main` and `LG00B.TPP.Main`. If the release renames those modules,
  only these two import lines change.
- **Package options:** the 4 new modules compile under the LG00 package's options (`autoImplicit false`, the five
  linters) with 0 diagnostics.
- **Box costs** (fresh compile, plain `lean`, 4 GB cap):
  - 64 of the 65 `LG00.Box.*` modules pass: 204 CPU-s in total, largest RSS 3.06 GB (`Balls.T37`), 0 warnings.
  - **`LG00.Box.Balls.T38` is killed at 4 GB** (exit 137, RSS 5.45 GB at the kill). It is the third twin of
    `LG00.TP/TPP.Balls.T38`: the same jet ops `[7600, 7800)`, chunked by the jet's `OPS_PER_DEF = 200`. LG00-T2 ran
    those twins solo at a 7152M cap (6.0 GB charged).
  - A from-scratch release build therefore needs `LG00.Box.Balls.T38` in the same solo list, or a re-chunked jet.
    That decision is the orchestrator's; I ran nothing above 4 GB.
- **The whole check in a Lake build:** `lake build LG00.Confinement.Theorem1`, then `#print axioms
  LG00.Confinement.lg00_confinement`. Expected: `[propext, Classical.choice, Quot.sound]`.

**Resume after reboot (supersedes the notes below for this phase):**
- Nothing of mine runs, and the final theorem is built.
- After the reboot, `scripts/lg00conf/build_final.sh` re-confirms it in under 1 minute, once the bridge
  (`v2-packed-cons/.lake/v2-packed-bridge`) and the packed packages are back in place. Their paths are in
  `scripts/lg00conf/env.sh`.
- Pending: the port into `lg00-release` when kamx-pk-gen asks (branch and worktree from it), and the outcome of
  AUDIT-LG00-CONF-PACKED-1.
- Scratch is under `/home/scott/KAM-dev-worktrees/lg00-conf/.lake/conf-final`, which survives the reboot:
  - `optcheck/`: the options check and the box costs;
  - `logs/box_costs.tsv`: one row per box module.

## LG00-CONF-PACKED: the final theorem by the packed route (2026-11-01, BUILT 22:26 UTC)

**`LG00.Confinement.lg00_confinement` is proved, with no hypotheses:**
- **Build:** `scripts/lg00conf/build_final.sh` printed `FINAL OK`. Timings: `Theorem1` 0.85 CPU-s;
  `TPP/Final/Conf` 11.5 s; `BoxCheck` 2.3 s; `Common` 0.9 s; `Assembly` 0.9 s. Every process stayed under the 4 GB
  cap.
- **Axioms:** `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `lg00_confinement`,
  `LG00.TP.lg00_kamTorusStatement_packed`, `LG00.TPP.lg00_kamTorusStatement_packed` and
  `LG00.TPP.lg00_hamBounds_packed`.
- **Shared files:** all 822 files the overlay shares with lg00-packed are identical.
- **Inputs (sha256 prefixes):**
  - `LG00B/TP/Main.olean` `949ad771550c328c`;
  - `LG00B/TPP/Main.olean` `826a8b9078ca67d8` (`.server` `60409914cf51f18a`, `.private` `b8b9f003f05e1765`);
  - `LG00B/TPP/Fields.olean` `b8de0b118de55a07`;
  - `LG00P/TPP/PK/MainJ.olean` `6228edcbef26777f` (kamx-pk-gen, 22:23).
- **If kamx-pk-gen rebuilds the PK oleans** (for example a line re-wrap) and kamx-pk-cons rebuilds the bridge,
  re-run `build_final.sh`; it takes seconds.


Owner decision (21:35 UTC): LG00 goes by the packed route. `T′` and `T″` come from kamx-pk-gen's jet route on
kamx-packed's certificate copies (`LG00P.X.pk_kamTorusStatement`, module `LG00P.X.PK.MainJ`, package
`v2-packed-gen-int/.lake/lg00p`). kamx-pk-cons' bridge `LG00B.X.Main` carries them to LG00's own certificates
and constants. The bridge is compiled with plain `lean` into `v2-packed-cons/.lake/v2-packed-bridge/build/lib/lean`.

**Consumed names** (bridge, LG00's constants):
- `LG00.TP.lg00_kamTorusStatement_packed : LG00TorusStatement LG00.TP.lg00Cert lg00OmegaStar lg00WindowTP` (built);
- `LG00.TPP.lg00_kamTorusStatement_packed : LG00TorusStatement LG00.TPP.lg00Cert lg00OmegaStarPP lg00WindowTPP`
  (after GEN-TPP);
- `LG00.TPP.lg00_hamBounds_packed : checkHamBounds LG00.TPP.lg00Cert = true` (after GEN-TPP; the copy's
  `LG00P.TPP.lg00_hamBounds` through `checkHamBounds_congr`).

**Modules** (`applications/lg00/LG00/Confinement/`, mine):

| module | content | status |
|---|---|---|
| `Final/BoxCheck` | `conf_boxDeriv : checkBoxDeriv LG00.TP.lg00Cert lg00ConfBox = true` (LG00-T2's disc pass `LG00.Box.lg00BoxSlpBalls`; the jet rewritten by `lg00Ham_jet` before both kernel decisions) | built, 3.7 s, 2.4 GB |
| `Final/Common` | `conf_commonChecks : checkConfCommon LG00.TP.lg00Cert LG00.TPP.lg00Cert … lg00ConfBox = true` | built, 1.4 s |
| `Final/Assembly` | `lg00_confinement_of_tori hT₁ hT₂ hh₂`: `lg00_confinement_assembly` at the two real certificates, every check discharged. It uses LG00-T2's `LG00.X.conf_*` (`X/Final/Conf`), `LG00.X.lg00_checkStatic` (`X/Final/Static`), `LG00.TP.lg00_hamBounds` (`TP/Balls/HamBounds`), `conf_boxDeriv` and `conf_commonChecks`. Left as hypotheses: the two torus statements and `T″`'s Hamiltonian bounds | built, 1.8 s |
| `Theorem1` | **`lg00_confinement`**, the §7 statement verbatim, hypothesis free: `lg00_confinement_of_tori` applied to the three bridge theorems | built 22:26, 0.85 s |

- **Statement:** that of the §7 template, with `LG00.lg00ConfBox`.
- **Why not `LG00.Confinement.Main`:** the final theorem cannot go there, because the torus modules import it. Hence
  the new module `Theorem1`.
- **`T′` probe** (scratch, not committed): the probe passes `LG00.TP.lg00_kamTorusStatement_packed` to
  `lg00_confinement_of_tori`, and it elaborates. `#print axioms` of `lg00_kamTorusStatement_packed`
  (TP), `lg00_confinement_of_tori`, `conf_boxDeriv` and `conf_commonChecks`: `[propext, Classical.choice,
  Quot.sound]`.

**Build environment** (no Lake; nothing written outside `lg00-conf/.lake/conf-final`, which survives the reboot):
- **`scripts/lg00conf/env.sh`:** the `LEAN_PATH`, in this order:
  1. the overlay `$CF/olean`;
  2. the bridge;
  3. `lg00p`;
  4. `lg00-packed`;
  5. the int core and its packages.

  This is the order kamx-pk-cons compiles the bridge in.
- **`reuse.py`:** reuses LG00-T2's built modules from `lg00-app` by hardlink: the box disc pass (64 modules),
  `TP/Final/Conf`, `TPP/Final/Static`, …. It reuses a module only if every import outside the reused set has the same
  `.olean`/`.server`/`.private` hashes in the packed environment as in `lg00-app`, which is Lake's own staleness
  test. Result: 341 of 343 modules reusable. It compiles the rest: `TPP/Final/Conf` (23 s, 2.2 GB).
- **`overlay.sh`:** symlinks `lg00-packed`'s `LG00` tree into the overlay. Plain `lean` takes all of `LG00.*` from
  the first root that has `LG00/`.
- **`lean1.sh`:** one module at a time, 4 GB cap, `nice -n 5`, `LEAN_NUM_THREADS=1`, and a wait while user anon is
  above 20 GB.
- **`build_final.sh`:**
  1. runs reuse and the overlay;
  2. checks that every overlay file that `lg00-packed` also has is byte-identical to it (822 files, all identical,
     among them `LG00.TPP.Data.*`, which are the same inodes as the bridge's);
  3. copies my modules from the repo and compiles them;
  4. prints the axioms of `lg00_confinement` and of the bridge theorems, then prints `FINAL OK` or fails.

  `--prep` stops before `Theorem1`: it passes (`PREP OK`).

**The command at GEN-TPP** (after kamx-pk-cons reports `LG00B.TPP.Main` built):
```
cd /home/scott/KAM-dev-worktrees/lg00-conf && scripts/lg00conf/build_final.sh
```
It stops with `NOT READY` if `LG00B/TPP/Main.olean*` is missing. Expected: under 1 minute, under 2.5 GB.

**Erratum (LG00-T2, generated `LG00/ConfCommon.lean` on `lg00-app`, never built before).**
- **Symptom:** compiled here, it was killed at the 4 GB cap (`exit 137`, maxrss 5.6 GB).
- **Cause, probably:** in `conf_box` the third argument, `(by decide +kernel)`, decides
  `boxSlotsOk c.ham.jet lg00BallAcc40.reverse m M`. Without the rewrite, the kernel must compile `lg00Ham`'s jet
  itself.
- **Evidence:** the same statement with `lg00Ham_jet` rewritten first builds in 3.7 s at 2.4 GB (`conf_boxDeriv`),
  and `conf_common` alone builds in 1.4 s.
- **Fix:** emit the rewrite (`show boxSlotsOk lg00Ham.jet _ _ _ = true; rw [lg00Ham_jet]; decide +kernel`).

**Deviations:**
- `conf_static`/`conf_hamBounds` of the template (in `X/Main.lean`, which imports the existing route's full check)
  are replaced by `LG00.X.lg00_checkStatic` and, for `T′`, `LG00.TP.lg00_hamBounds` (the same Bool facts, from
  their own modules). For `T″` they are replaced by the bridge's `lg00_hamBounds_packed`.
- `conf_box`/`conf_common` are replaced by `conf_boxDeriv`/`conf_commonChecks` (same statements).

### Resume after reboot (05:00 UTC Mon 2 Nov; `/tmp` is wiped)

- **What survives:** the sources are committed on `lg00-conf2` (worktree `/home/scott/KAM-dev-worktrees/lg00-conf`,
  which now has `lg00-conf2` checked out; the old `lg00-conf2` worktree was removed). The overlay and logs are in
  `/home/scott/KAM-dev-worktrees/lg00-conf/.lake/conf-final`, under `/home`, so they survive.
- **Before any Lean process:** check `grep '^anon ' /sys/fs/cgroup/user.slice/user-1004.slice/memory.stat`;
  `lean1.sh` waits above 20 GB.
- **If `LG00B.TPP.Main` exists:** run `scripts/lg00conf/build_final.sh`. Expected: `FINAL OK`.
- **If not:** run `scripts/lg00conf/build_final.sh --prep` (expected `PREP OK`), then wait for kamx-pk-cons'
  note.
- **If the packed packages moved:** edit the paths at the top of `scripts/lg00conf/env.sh` and
  `scripts/lg00conf/reuse.py` (`INT`, `LG00_PKG`, `LG00B_BUILD`, `APP`).

## LG00-CONF-F1 (2026-11-01; docs only)

AUDIT-LG00-T2-STMT-1 F1: LG00-T2's `LG00.TP/TPP.lg00_kamTorus` has three conjuncts (TF1, the energy pin
`lg00Cert.params.E0 = lg00Kappa / lg00Ell * lg00EStarQ`, the torus with its window), so it is not an
`LG00TorusStatement`. Changes in `docs/campaign/design/LG00-CONFINEMENT.md`:
- **§7 template:** passes `LG00.TP.lg00_kamTorusStatement` and `LG00.TPP.lg00_kamTorusStatement` (the two-conjunct
  form, `⟨lg00_kamTorus.1, lg00_kamTorus.2.2⟩`, in `TP/Main.lean` and `TPP/Main.lean` on `lg00-app`) to
  `lg00_confinement_assembly`.
- **The name table:** gives both theorems with their real types, and the files where all of LG00-T2's names are
  (`X/Main.lean`, `X/Final/Conf.lean`, `Box/Data.lean`, `ConfCommon.lean`). I checked them against `lg00-app`
  (`77d65c0c`) and they match the template.
- **The `LG00TorusStatement` note** (formerly "an expanded conjunction is accepted by definitional unfolding") and
  the §3 note: now say that only the two-conjunct form unfolds, and that the pin is TF2 (`conf_energy`).
- **Placement (found while fixing F1):** the hypothesis-free `lg00_confinement` cannot be appended to
  `LG00.Confinement.Main`, because `LG00.TP.Final.Freq` imports it (import cycle). The template now puts it in a new
  module `LG00.Confinement.Theorem1` importing `LG00.TP.Main`, `LG00.TPP.Main` and `LG00.ConfCommon`. The §5 module
  table is updated to match.
- **Pending Lean change:** the module docstring of `LG00/Confinement/Main.lean` still calls `LG00TorusStatement` "the
  shape of LG00-T2's two torus theorems" and says the final theorem is appended there. It will be reworded when
  `Theorem1` is written, after the kernel run; no Lean is touched now.

## LG00-CONF-SWITCH (2026-11-01)

`LG00.Confinement` now uses the core confinement lemmas (`lift-conf`, landed on `main` at `ad43b900`).
- **Merge:** `origin/main` (`ad43b900`) merged into `lg00-conf2` without conflicts; the generated roots were already
  current (`gen_root_imports.py --check`: rc 0, no message).
- **Deleted:** `LG00/Confinement/{GlobalODE,Level,Periodic,TwoTorus}.lean` (the duplicates). `LG00.Confinement` keeps
  14 modules.
- **Imports:** `Field` imports `KAM.Application.Confinement.Periodic`; `CertTorus` imports
  `KAM.Application.Confinement.TwoTorus`. `open KAM.Application.Confinement` is added to Field, Facts, CertTorus,
  Bridge, Instance, Main and Check/{Embedding, InitEval, InitData, Box, Assemble}.
- **API change, `Instance`:** `twoTorus_confinement` no longer takes `Continuous H` (the `continuous_lg00Hc` argument
  is dropped). Its new uniqueness conjunct is discarded (`⟨w, hw0, hw, -⟩`), since `lg00_confinement_of` keeps its
  own interval-form uniqueness (`lg00_solution_unique_Ioo`). `continuous_lg00Hc` stays in `Field` (still true;
  now unused here). No statement in `LG00.Confinement` changed.
- **Builds (in the package, one at a time, 4 GB cap, `nice -n 5`):**
  - `lake build --no-build LG00.Confinement.Main` beforehand: only the two new core leaves
    (`KAM.Application.Confinement.{GlobalODE,Level}`) were out of date; no Mathlib or other core rebuild.
  - Core `KAM.Application.Confinement.{GlobalODE, Level, Periodic, TwoTorus}`: `exit 0`, 2.8–6.6 s, ≤ 1.49 GB.
  - All 14 `LG00.Confinement.*` modules: `exit 0`, ≤ 9.1 s, ≤ 1.58 GB, no warnings in `LG00/Confinement`. The 11
    downstream of `Field` were rebuilt (`Built`); `InitialPoint`, `Localize` and `Check/RealFourier` were up to date.
- **`#print axioms`:** `twoTorus_confinement` (core), `lg00_solution_unique_Ioo`, `lg00_confinement_of`,
  `lg00ConfFacts_of_checks`, `lg00_confinement_of_checks`, `lg00_confinement_assembly` and `lg00RhoData_check` all give
  `[propext, Classical.choice, Quot.sound]`.
- **Source checks:** lines ≤ 100; no `sorry`/`admit`/`axiom`/`native_decide`/options in `LG00/Confinement`.
- **`scripts/lint_sources.sh`:** `check_lean_modules: PASS (3758 Lean files)` and `FROZEN-ANCHOR GUARD OK`; the ABI
  stage stops on the seeded snapshot's missing `FixedSunPlanetaryKAM.olean`, as before.
- **Older sections:** where they below mention `LG00.Confinement.{GlobalODE,Level,Periodic,TwoTorus}`, read the core
  `KAM.Application.Confinement.*` modules.

## LG00-CONF-MAIN draft (2026-11-01)

`applications/lg00/LG00/Confinement/Main.lean`, built in the package (3.4 s, 1.5 GB, no warnings):
- `LG00TorusStatement`, the shape of LG00-T2's two torus theorems (TF1 ∧ certified torus with window);
- the windows `lg00WindowTP`, `lg00WindowTPP` (eq. (51), `s₀ = 1 + 10⁻⁶`);
- `lg00_confinement_assembly` (two statements + `TorusCheckData` ×2 + `BoxData` + the checks ⇒ the confinement
  statement; `ρd := lg00RhoData` fixed).

The hypothesis-free `lg00_confinement` (exact text and the suggested names of LG00-T2's theorems and check proofs)
is design §7. It is one application of `lg00_confinement_assembly`, appended to `Main.lean` once `LG00.TP`,
`LG00.TPP` and the box data exist.

## LG00-CONF-RANGE (2026-11-01): optional tighter torus ranges

kamx-adapt's real-torus action-range check is wired in as an optional, per-torus source of the torus ranges. The
domain-clause route is kept as the default (design §4R, revision 5).
- **`Facts`:** `TorusFacts` carries `lo`, `hi` and `range : TorusRange c lo hi`. Per coordinate, this is either the
  domain clause `[rangeLo, rangeHi] ⊆ [lo, hi]`, or an emitted-torus bound `|A_j − ctr| ≤ r` on real angles with
  `[ctr − r − disp, ctr + r + disp] ⊆ [lo, hi]`.
- **`CertTorus`:** `realRestriction_mem_torusRange` puts the exact torus in `[lo, hi]`. In the action case it uses
  `|k_j − Re K_j| ≤ disp`.
- **Instance:** `certGraphTorus` and the instance use the range.
- **`Check/Embedding`:** `torusLo`, `torusHi` and `checkTorusRange` (kamx-adapt's `checkActionRangeReal` for both
  actions), and `checkTorusRange_sound`.
- **`Check/Assemble`:** `TorusCheckData.actRange := none` by default; new hypotheses `checkTorusRange cᵢ
  dᵢ.actRange`; `checkConfCommon c₁ c₂ d₁ d₂ B`.
- **Checks:**
  - every affected module rebuilt in the package (4 GB cap), plus `KAM.Application.Transport`/`Observables`;
  - no warnings in `LG00/Confinement`; lines ≤ 100;
  - axioms unchanged, `[propext, Classical.choice, Quot.sound]` (`lg00ConfFacts_of_checks`,
    `lg00_confinement_of_checks`, …).

## LG00-CONF-FACTS (2026-11-01): the facts from `Bool` checks

**Result.** Branch `lg00-conf2`, with `v2-adapt 30a0c3ba` merged a second time for kamx-adapt's real-torus checks.
- `LG00.Confinement.lg00ConfFacts_of_checks` builds `LG00ConfFacts c₁ c₂` from:
  - the Hamiltonian identity `IsLG00Ham cᵢ.H` (TF1, conjunct 1 of the torus theorems);
  - the certifier's `checkStatic`/`checkHamBounds`;
  - passing `Bool` checks on the certificates' own data and on the emitted constants.
- It is parametric in the certificates and contains no data.
- `lg00_confinement_of_checks` is the end-to-end theorem: the two certified-torus statements plus these hypotheses
  give the confinement statement.
- The exact list of checks and data fields for LG00-T2 is design §4R (revision 4).

**Files** (`applications/lg00/LG00/Confinement/Check/`, 1186 lines):

| Module | Content |
|---|---|
| `RealFourier` | real-torus bounds of real Fourier data, with no strip inflation: `‖P(x)‖ ≤ polyMagUp P` and `‖DP(x)‖ ≤ 2π·polyDerivUp P`, and the same for components `(2π)^d P` |
| `Embedding` | TF2 `checkEnergyLevel`, TF5 `checkActRow`, TF6 `checkAngleSup`, their soundness, and `torusFacts_of_checks` (TF4 and TR1 from `checkAngleGraphReal_sound`) |
| `InitEval` | TF7: `checkRhoEncl`, `checkSepLower`, `checkSepUpper`. These evaluate the emitted `a₁` at any initial angle in `CertBall` arithmetic: `e^{2πiθ₀ⱼ} = (X₀ⱼ + iY₀ⱼ)/ρⱼ` from rational `ρ` bounds, power tables, `Σ (c χ_k + c̄ χ̄_k)`, times `(2π)^d` |
| `InitData` | `lg00RhoData` (the `ρⱼ` to `10⁻⁴⁴`) with `lg00RhoData_check : checkRhoEncl lg00RhoData = true` (`decide +kernel`) |
| `Box` | CF2/CF3: `checkBoxDeriv` runs the disc pass of the certificate's jet on a polydisc over the box. `checkBoxDeriv_of_balls` takes the pass as an equation, so it can be chunked; `checkBoxDeriv_sound` is built on `der₂_of_complex`/`der₁_of_complex` |
| `Assemble` | `TorusCheckData`, TR2 `checkTR2Lower`/`Upper`, CF1/RB `checkConfCommon`, `lg00ConfFacts_of_checks`, `lg00_confinement_of_checks` |

**Checks.**
- **Builds:** `lake build LG00.Confinement.Check.<M>` in `applications/lg00`, one module at a time under a 4 GB
  cap. Every module `exit 0`, no warnings in `LG00/Confinement`, lines ≤ 100, no `sorry`/`native_decide`/options.
  The rebuilt `KAM.Application.*` (`v2-adapt 30a0c3ba`) and the earlier `LG00.Confinement.*` also build.
- **Axioms:** `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `lg00ConfFacts_of_checks`,
  `lg00_confinement_of_checks`, `checkSepLower_sound`, `checkSepUpper_sound`, `checkBoxDeriv_sound`,
  `checkActRow_sound` and `checkAngleSup_sound`.
- **Probe of the TF7 kernel cost** (synthetic, not certificate data): the old certificate's data are on `lg00-cert`
  under `KAM.LG00Cert`, not in the package, so I used a stand-in.
  - Setup: a `CertRealPoly LGF` with 683 terms, `|k₀| ≤ 24`, `|k₁| ≤ 12`, mantissas of size `10⁻³` at `2⁻¹²⁸`.
  - `decide +kernel` of `checkSepLower`'s comparison took 6.5 s with a 2.33 GB peak. The bare import of the closure
    takes 3.1 s and 1.78 GB, so TF7 itself costs about 3.4 s and 0.55 GB.
- **Feasibility on the double-precision `T′`:** see §4R. TR2 has a margin of about `0.003` in `a₁` with the
  coefficient-sum bounds.

**Open.**
- **TF1** stays an input: the identity is conjunct 1 of LG00-T2's theorems. `lg00Ham` and its `hamCheck` are not
  in the package yet.
- **The disc pass for CF2/CF3** is the one expensive check. It is the same computation as `checkHamBounds`' pass
  on another polydisc, so it uses LG00-T2's chunk machinery through `checkBoxDeriv_of_balls`.
- **Tighter torus ranges** from kamx-adapt's `checkActionRangeReal` are available if RB3 is tight; they are not
  wired in.
- `Main.lean` (no hypotheses) still waits on LG00-T2's data and theorems.

## LG00-CONF-PORT (2026-11-01): built in the package

Branch `lg00-conf2`, worktree `/home/scott/KAM-dev-worktrees/lg00-conf2`, from `lg00-app` at `a7204533`. Local
commits only. Steps:
- **Merge.** `v2-adapt` was merged (`d7e7d22c`) and the merge was clean. Besides `KAM/Application/*` it changes only
  the generated `KAM.lean`/`KAM/Root/Application.lean`, `README.md` and docs.
- **Seeding.** Both `.lake` directories (root and `applications/lg00`) were seeded with `cp -al` from `lg00-app`.
  `privatize-traces.sh` ran on both (10000 and 184 files).
- **Port.** The modules are now `applications/lg00/LG00/Confinement/*.lean` against the package's `LG00.*` names
  (`LG00.Physical.Transport`).

**Before building** (`cd applications/lg00`):
- `lake build --no-build` of the default target: `All targets up-to-date (3458 jobs)`.
- `lake build --no-build LG00.Confinement.Instance`: out of date were only `KAM.Application.RealTorus`/`Graph` (and
  above them `Certified`, `GraphCert`) and the `LG00.Confinement` modules. No Mathlib or core module was stale.

**Changes in the port:**
- **TF1 is now `IsLG00Ham c.H`.** This is the Hamiltonian identity, verbatim conjunct 1 of `lg00_kamTorus`:
  `∀ θ a, (∀ j, 0 < lg00Act a j) → c.H (ι θ, ι a) = ((κ/ℓ) H₁₁(ξ, η) : ℂ)`. It replaces `c.ham = lg00Ham`.
  - **Why:** the package has no `lg00Ham`, `Reify` or `lg00_ham_identity` yet, and this branch has no `KAM.LG00Cert`.
    The identity is all the proofs ever used.
  - **Result:** no module of mine depends on `lg00Ham`. LG00-T2 discharges TF1 with its conjunct 1 (or
    `lg00_ham_identity`).
  - **Bridges:** `der₂_of_complex`, `der₁_of_complex` and `lg00Hc_fderiv_act_eq` take any `h` with `IsLG00Ham h`
    and `IsRealHolo D h`.
- **Local uniqueness on intervals (`Bridge.lean`).** The instance's uniqueness conjunct is now the interval form:
  ```lean
  theorem lg00_solution_unique_Ioo {z z' : ℝ → Phase} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
      (hz : ∀ t ∈ Ioo a b, HasDerivAt z (lg00H11Field (z t)) t)
      (hz' : ∀ t ∈ Ioo a b, HasDerivAt z' (lg00H11Field (z' t)) t) (h0 : z t₀ = z' t₀) :
      ∀ t ∈ Ioo a b, z t = z' t
  ```
  The proof is a clopen argument in the connected subtype `Ioo a b`, with local Lipschitz bounds from the
  analyticity of `lg00H11Field`. The conjunct reads:
  ```lean
  (∀ (a b : ℝ) (z' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)), a < 0 → 0 < b → z' 0 = lg00Table3 →
    (∀ t ∈ Set.Ioo a b, HasDerivAt z' (lg00H11Field (z' t)) t) →
      ∀ t ∈ Set.Ioo a b, z' t = z t)
  ```
  Every solution through the Table 3 point on an open interval around `0` is the restriction of `z`. This replaces
  the global-solution form; the rest of the statement below is unchanged.

**Build** (`lake build <M>` in `applications/lg00`, one module at a time, `systemd-run --scope -p MemoryMax=4G`,
`LEAN_NUM_THREADS=1`, `nice -n 5`; wall time and the max RSS of the build):

| Module | Wall | Max RSS |
|---|---:|---:|
| `KAM.Application.RealTorus` / `Graph` / `Certified` / `GraphCert` | 3.2 / 3.4 / 3.9 / 3.6 s | ≤ 1.55 GB |
| `LG00.Confinement.GlobalODE` / `Level` / `TwoTorus` / `Periodic` | 3.4 / 5.4 / 4.0 / 2.7 s | ≤ 1.50 GB |
| `Localize` / `InitialPoint` / `Field` / `Facts` | 4.7 / 3.8 / 8.6 / 3.4 s | ≤ 1.56 GB |
| `CertTorus` / `Bridge` / `Instance` | 4.6 / 3.2 / 5.0 s | ≤ 1.57 GB |

- Every build was `exit 0` with no warning in `LG00/Confinement`.
- `#print axioms`: `lake env lean` on a scratch file, 3.5 GB peak. All of `lg00_confinement_of`,
  `twoTorus_confinement`, `certGraphTorus`, `lg00_solution_unique_Ioo`, `der₂_of_complex`, `der₁_of_complex` and
  `exists_global_solution` give `[propext, Classical.choice, Quot.sound]`.

**`scripts/lint_sources.sh`** (this worktree): `check_lean_modules: PASS (3707 Lean files)`, `FROZEN-ANCHOR GUARD
OK`; no forbidden-token, line-length or generated-root findings. It exits 1 only at the ABI stage, on an olean missing
from the seeded snapshot (`KAM/Frozen/Planetary/Theorems/FixedSunPlanetaryKAM.olean`; not related to these modules,
as on `lg00-conf`).

**For the package owner (not mine to edit):** the root `LG00.lean` ("imports every module of the package") does not
import `LG00.Confinement.*` yet. Adding `public import LG00.Confinement.Instance` (whose closure is all eleven
modules), or each module, puts them in the default target.

**Still open:**
- `Main.lean`, the final theorem without hypotheses, once LG00-T2's two theorems and the `LG00ConfFacts` proofs
  land.
- The handoff below describes the `lg00-conf` stage. Its "Porting" open issue is resolved by this section, and its
  facts are revision 3 (TF1 above).

## Answer

**The confinement theorem is proved, conditionally on its two kinds of input.** The inputs are the two
certified-torus statements and the named certificate-side facts `LG00ConfFacts c₁ c₂`, which LG00-T2 will provide.
The result is `LG00.Confinement.lg00_confinement_of` (`applications/lg00/LG00/Confinement/Instance.lean`).

It states that the solution `z` of Hamilton's equations of LG00's (11), started at the Table 3 point:
- exists for all time;
- is the only global solution through that point;
- keeps the energy `H₁₁(Table 3)`;
- keeps both normal-mode actions in explicit open intervals;
- lies, at every time, strictly between the two certified tori: over its own angle, its chart action `a₁` is
  strictly between theirs.

Axioms: `[propext, Classical.choice, Quot.sound]`. No `sorry` and no heartbeat options.

**Not built under `applications/`.** As instructed, every module was compiled from a scratch copy, with
`lake env lean`, one process at a time under a 4 GB cap. Two inputs are not on this branch yet:
- **kamx-adapt's adapter:** `KAM.Application.{RealTorus,Graph,Certified,GraphCert}` at `v2-adapt c19e86d8`, compiled
  from scratch copies against this worktree's core;
- **the LG00 model:** referenced under its current names `KAM.LG00Cert.*` (Model, Ham, `Physical.{Chart,Transport,
  HamIdentity}`). On `lg00-app` the same files live under `LG00.*`; see "Porting" below.

**The final theorem without hypotheses (`LG00.Confinement.lg00_confinement`, `Main.lean`)** is a short application
of `lg00_confinement_of` to:
- LG00-T2's two theorems, each in the form `∃ K s, lg00TorusWith c ω K s ∧ window`;
- LG00-T2's proofs of the `LG00ConfFacts` fields.

I write it as soon as those land; the statement is fixed below.

## Files (`applications/lg00/LG00/Confinement/`, 1697 lines)

| Module | Imports | Content |
|---|---|---|
| `GlobalODE` (128) | Mathlib | `exists_global_solution` (bounded globally Lipschitz autonomous field ⇒ solution on ℝ: Picard–Lindelöf on `[−n−1, n+1]`, glued by uniqueness); `clampBox` (1-Lipschitz, identity on the box) |
| `Level` (175) | Mathlib | `Phase`, `boxSet`; `eq_of_energy_eq` (on the box, a level point is determined by `(θ, a₁)` when `∂H/∂a₂ < 0`); `face_of_cone` (the faces `a₂ = α₂, β₂` are off the level between the tori) |
| `TwoTorus` (255) | the two above | `GraphTorus`; **`twoTorus_confinement`** (the general 2-dof non-crossing/confinement theorem, chart level) |
| `Periodic` (93) | Mathlib | `exists_lipschitzOnWith_of_periodic` (a `C¹` `ℤ²`-periodic map is Lipschitz and bounded on `ℝ² × [α, β]`) |
| `Localize` (139) | adapter | `abs_act₁_sub_le` (the exact torus's `a₁` is `(Λ + d/ρ)`-Lipschitz), `norm_angle_sub_le`, **`abs_act₁_sub_ref_of_angle`** (localization over an angle) |
| `InitialPoint` (176) | `KAM.LG00Cert.Physical.Transport` | `lg00Table3`, `lg00EStarQ` (`lg00H11_table3`), `lg00X0Q`, `lg00Y0Q`, `lg00I0Q`, `lg00A0Q`, `lg00IsInitAngle`, `exists_isInitAngle`, `lg00Psi_of_isInitAngle`, `lg00NormalAction`, `lg00NormalAction_lg00Psi` |
| `Field` (136) | Transport, `Periodic` | `fderiv_hamiltonianVectorField` (`DH(X_H) = 0`), analyticity/continuity/periodicity of `lg00Hc` and `X_{lg00Hc}`, `exists_lipschitz_hamField` |
| `Facts` (138) | adapter, `KAM.LG00Cert.Ham` | `TorusFacts`, `LowerFacts`, `UpperFacts`, `LG00ConfFacts` (design §4, revision 2) |
| `CertTorus` (163) | `HamIdentity`, the above | `realHam_eq_lg00Hc`, `re_mem_range_of_ball` (domain clause ⇒ action range), **`certGraphTorus`** (a certified LG00 torus as a `GraphTorus`, via the adapter), `abs_graph₁_sub_le` |
| `Bridge` (102) | `CertTorus` | `lg00Hc_fderiv_act_eq`, **`der₂_of_complex`, `der₁_of_complex`** (CF2/CF3 from complex bounds on a domain), `lg00_solution_unique` |
| `Instance` (192) | all | **`lg00_confinement_of`** |

Design doc: `docs/campaign/design/LG00-CONFINEMENT.md`. This handoff: `docs/campaign/handoffs/LG00-CONF.md`.

## Exact statements

The general lemma (pure mathematics, Mathlib only):

```lean
structure GraphTorus (V : Phase → Phase) (H : Phase → ℝ) (E : ℝ) (lo hi : Fin 2 → ℝ) where
  k : (Fin 2 → ℝ) → Phase
  Θ : (Fin 2 → ℝ) → Fin 2 → ℝ
  ν : Fin 2 → ℝ
  continuous_k : Continuous k
  continuous_Θ : Continuous Θ
  angle_Θ : ∀ φ, (k (Θ φ)).1 = φ
  Θ_angle : ∀ θ, Θ (k θ).1 = θ
  hasDerivAt_orbit : ∀ θ t, HasDerivAt (fun s : ℝ => k (θ + s • ν)) (V (k (θ + t • ν))) t
  energy : ∀ θ, H (k θ) = E
  mem_Icc : ∀ θ, (k θ).2 ∈ Icc lo hi

theorem twoTorus_confinement {V : Phase → Phase} {H : Phase → ℝ} {E : ℝ}
    {α β lo₁ hi₁ lo₂ hi₂ : Fin 2 → ℝ} {K : ℝ≥0} {C m : ℝ}
    (T₁ : GraphTorus V H E lo₁ hi₁) (T₂ : GraphTorus V H E lo₂ hi₂)
    (hV : LipschitzOnWith K V (boxSet α β)) (hVC : ∀ p ∈ boxSet α β, ‖V p‖ ≤ C)
    (hH : Continuous H) (hHd : ∀ p ∈ boxSet α β, DifferentiableAt ℝ H p)
    (hHV : ∀ p ∈ boxSet α β, fderiv ℝ H p (V p) = 0)
    (hm : 0 < m) (hHm : ∀ p ∈ boxSet α β, fderiv ℝ H p ((0 : Fin 2 → ℝ), Pi.single 1 1) ≤ -m)
    (hlo₁ : α ≤ lo₁) (hhi₁ : hi₁ ≤ β) (hlo₂ : α ≤ lo₂) (hhi₂ : hi₂ ≤ β)
    (hα₀ : α 0 < lo₁ 0) (hβ₀ : hi₂ 0 < β 0)
    (hface : ∀ θ a, lo₁ 0 ≤ a 0 → a 0 ≤ hi₂ 0 →
      (a 1 = β 1 → H (θ, a) < E) ∧ (a 1 = α 1 → E < H (θ, a)))
    {w₀ : Phase} (hw₀ : w₀ ∈ boxSet α β) (hw₀E : H w₀ = E)
    (hw₀₁ : T₁.graph₁ w₀.1 < w₀.2 0) (hw₀₂ : w₀.2 0 < T₂.graph₁ w₀.1) :
    ∃ w : ℝ → Phase, w 0 = w₀ ∧ ∀ t, HasDerivAt w (V (w t)) t ∧
      (∀ j, α j < (w t).2 j ∧ (w t).2 j < β j) ∧ H (w t) = E ∧
      T₁.graph₁ (w t).1 < (w t).2 0 ∧ (w t).2 0 < T₂.graph₁ (w t).1
```

The LG00 instance:

```lean
theorem lg00_confinement_of {α₁ α₂ : Type} [CertArith α₁] [LawfulCertArith α₁] [CertArith α₂]
    [LawfulCertArith α₂] {c₁ : TorusCertificate 2 α₁} {c₂ : TorusCertificate 2 α₂}
    {ω₁ ω₂ : Fin 2 → ℝ} {P₁ P₂ : ℝ → Prop}
    (hT₁ : ∃ Kinf sinf, lg00TorusWith c₁ ω₁ Kinf sinf ∧ P₁ sinf)
    (hT₂ : ∃ Kinf sinf, lg00TorusWith c₂ ω₂ Kinf sinf ∧ P₂ sinf)
    (hF : LG00ConfFacts c₁ c₂) :
    ∃ z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      z 0 = lg00Table3 ∧ (∀ t, HasDerivAt z (lg00H11Field (z t)) t) ∧
      (∀ z' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ), z' 0 = lg00Table3 →
        (∀ t, HasDerivAt z' (lg00H11Field (z' t)) t) → z' = z) ∧
      (∀ t, lg00H11 (z t).1 (z t).2 = lg00H11 lg00Table3.1 lg00Table3.2) ∧
      (∀ t j, ((lg00Ic j + lg00Ell * hF.boxLo j : ℚ) : ℝ) < lg00NormalAction (z t) j ∧
        lg00NormalAction (z t) j < ((lg00Ic j + lg00Ell * hF.boxHi j : ℚ) : ℝ)) ∧
      ∃ (K₁ K₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (s₁ s₂ : ℝ),
        lg00TorusWith c₁ ω₁ K₁ s₁ ∧ P₁ s₁ ∧ lg00TorusWith c₂ ω₂ K₂ s₂ ∧ P₂ s₂ ∧
        ∀ t, ∃ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), p ∈ lg00PositivePhase ∧ lg00Psi p = z t ∧
          ∃ θ₁ θ₂ : Fin 2 → ℝ,
            (realRestriction K₁ θ₁).1 = p.1 ∧ (realRestriction K₂ θ₂).1 = p.1 ∧
            (realRestriction K₁ θ₁).2 0 < p.2 0 ∧ p.2 0 < (realRestriction K₂ θ₂).2 0
```

The hypotheses of the instance: the two certified-torus statements (their `lg00TorusWith` conjunct, plus a
predicate on the same `s∞`, i.e. the eq. (51) windows of `Γ′`/`Γ″`) and `LG00ConfFacts c₁ c₂`. The structure's fields
are the facts TF1–TF7, TR1–TR2, CF1–CF3 and RB1–RB4 of design §4, revision 2. Each is a statement about certificate
data, about `lg00Hc` on the box, or a rational inequality, never about the exact tori. LG00-T2 has the list
(`lg00-app:docs/campaign/handoffs/LG00-T2.md`, item 4); revision 2 was relayed.

## Approach

All of it happens in the certificate chart `(θ, a)`, on the universal cover `ℝ² × ℝ²`.
1. **Graph tori.** A certified torus is a graph over the angles. kamx-adapt's `CertifiedTorusAt.isAngleGraph` takes
   `AngleNearId` (TF4) and the margin TR1, and gives `Θ = (torusAngle k)⁻¹`; `isRealModelTorus.congr` gives the flow
   and energy for `lg00Hc`. The domain clause bounds the torus's actions in `[centre ± (radius − μ/2)]`.
2. **The barrier and non-crossing.** The barrier is `g = a₁ − G(θ)`. On the level `H = E` inside the box,
   `∂Hc/∂a₂ ≤ −m < 0` pins `a₂`, so `g = 0` only on the torus. An orbit through a torus point is the torus orbit by
   uniqueness for the clamped field, and the initial point is on neither torus.
3. **Confinement.** The set of times at which the orbit is in the open box, on the level and strictly between the
   graphs is clopen in `ℝ`:
   - **open**, because energy is conserved inside the box;
   - **closed**, because a limit point is in the closed region, which lies in the open box by the faces
     (`face_of_cone`) and touches neither torus.
   Global existence: the field clamped to the box is globally Lipschitz and bounded (`Periodic`), so its solution
   is global (`GlobalODE`); since the orbit stays in the box, it is a solution of the true field.
4. **Separation at the initial point (`Localize`).** Over the initial angle φ₀ the torus's `a₁` is within
   `(Λ + disp/ρ∞)(Ū + disp) + disp` of the emitted torus's value at φ₀. This uses the adapter's Cauchy estimate at
   real points, TF5 and TF6. TF7 with TR2 then puts `a₀,₁` strictly between the tori.
5. **Physical time.** `z(τ) = Ψ(w(τ/(2πκ)))`, by LG00-PHYS's `lg00_transport`. The energy and normal-mode actions
   go through `Ψ` (`lg00NormalAction_lg00Psi`); uniqueness of solutions follows from analyticity of
   `lg00H11Field`, hence local Lipschitz bounds.

## Checks and output

- **Per module:** `scratchpad/chk.sh <module>` (`lake env lean -R … -o …`, `systemd-run --scope -p MemoryMax=4G`,
  `nice -n 5`, one process at a time). All 11 modules give no errors and no warnings. Times are 1.4–5.2 s and peak
  RSS 1.5–2.1 GB, which is the import baseline.
- **The adapter:** the four `KAM.Application` modules of `v2-adapt c19e86d8`, compiled as scratch copies against
  this worktree's core, give no errors.
- **`#print axioms`** (scratch file, peak RSS 3.7 GB):
  ```
  'LG00.Confinement.lg00_confinement_of' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.twoTorus_confinement' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.certGraphTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.abs_graph₁_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.lg00Psi_of_isInitAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.exists_lipschitz_hamField' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.face_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LG00.Confinement.exists_global_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Hygiene:**
  - no line over 100 characters (`awk`);
  - no `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/option overrides (`grep`);
  - `decide +kernel` only for the exact rational identities of the initial point (`Q⁻ᵀX₀ = ξ`, `QY₀ = η`,
    `QᵀQ⁻ᵀ = 1`, `I₀ > 0`).
- **One default-heartbeat timeout:** an `exact congrArg …` that unfolded `lg00Psi`. I refactored it into a `rfl`
  lemma (`lg00Hc_eq`); no option was used.
- **`scripts/lint_sources.sh`:** the only flag on my files was one docstring line in `Instance.lean` (135
  characters), since fixed in `78627e7e`. Everything else it reports is already on `lg00-cert`:
  - `scripts/sjs/lg00cert/BallsDump.lean`;
  - lines over 100 characters in `KAM/LG00Cert/Kernel|Pilot`;
  - the stale generated `KAM.lean`.

  It reports no module-check failure for my files. `FROZEN-ANCHOR GUARD OK`. The ABI stage stops on an olean
  missing from this worktree's snapshot (`KAM/Frozen/Planetary/Theorems/FixedSunPlanetaryKAM.olean`), as in
  LG00-PHYS's run.

## Open issues

1. **Porting to `lg00-app`.** Replace `KAM.LG00Cert` with `LG00` in the imports and drop the `open KAM.LG00Cert`
   lines. The modules used are `KAM.LG00Cert.Physical.Transport`, `KAM.LG00Cert.Ham` and
   `KAM.LG00Cert.Physical.HamIdentity`. The model and Transport are byte-identical up to the namespace on `lg00-app`.
   `lg00Ham` and `lg00_ham_identity` are not ported yet: `CertTorus.lg00Ham_eval_real` is the one place that uses
   the identity, and it is re-pointed to wherever LG00-T2 puts it.
2. **The adapter** must be merged into the core (`v2-adapt`) before the package builds.
3. **The final theorem** waits for LG00-T2's statements and facts. If the order of the tori in `a₁` turns out
   reversed (design §3), swap `c₁`/`c₂` in `Main`. If the cone RB3 fails, add the face-fact variant (design §4,
   "Fallbacks", ~30 lines).
4. **Uniqueness is among global solutions.** The local-interval version (a solution on `(a, b) ∋ 0` is `z` there)
   would need a Lipschitz bound on a compact set containing both orbits; it is not done.

## Suspected errata and deviations

- **Errata in LG00:** none found. Table 3 was checked against the page image of p. 8. The p. 23 numbers agree with
  ours: LG00 give the initial point at `P′₁ ∈ [1, 2.1]·10⁻⁵`; the double-precision `T′` gives `1.56·10⁻⁵` in `I₁`.
- **D-CONF-1, the model.** LG00's Theorem 1 is stated for (19), Birkhoff-normalized and truncated at order 70, with
  the Table 4 point (p. 3, below Theorem 1; E from (19) truncated at s = 35, p. 22). Following the brief, the theorem
  is about the secular model (11) and the Table 3 point. `E* = H₁₁(Table 3) = −1.6986715764625·10⁻⁷` lies in
  LG00 (52).
- **D-CONF-2, the region.** "Between the tori" is stated in the certificate chart: over the orbit's own angle, its
  action `a₁` is between the tori's. This replaces LG00's Kolmogorov coordinates `P′₁, P″₁`; it is the same order
  statement up to a near-identity change of variables.
- **D-CONF-3, naming.** `T′`, `T″` are `c₁`, `c₂` in Lean, because `′` and `″` are not identifier characters.
- **Owner question Q-CONF-1** (deferred, overnight mode): is the normal-mode-action corollary the right readable
  physical form? The alternatives are bounds on `(ξ, η)` or on the eccentricities through eq. (2). The conservative
  choice taken is the actions, which are exact and chart-free.
