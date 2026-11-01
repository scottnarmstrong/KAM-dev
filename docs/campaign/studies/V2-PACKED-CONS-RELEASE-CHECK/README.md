# An independent check of the LG00 release package (kamx-pk-gen's `lg00-release`), read only

kamx-pk-gen asked for this on 2026-11-01 around 23:40 UTC, while the release's from-scratch build was running. It
uses no Lean process: `scripts/packed/cons_release_check.py`, run against `lg00-release` `e5bdb5681`. The full output
is in `report.txt`.

| # | check | result |
|---|---|---|
| 1 | `LG00/<T>/Main.lean`: every theorem statement, the namespace and the `open` line are byte-identical to `lg00-app`'s committed files (git objects), for both tori (`lg00_kamTorus`, `lg00_kamTorusStatement`, `conf_static`, `conf_hamBounds`) | PASS. Only the imports, the docstring's proof sentence and the proofs differ |
| 1b | static scan: none of the statements' identifiers is declared twice in the release's `LG00` sources; `lg00Cert` appears only in each tree's `Data.Cert` | PASS. The elaborated identity is for Lean after the build |
| 2 | `LG00/<T>/Packed.lean` against the bridge `LG00B.<T>.Main` (V2-PACKED-CONS-BRIDGE): every bridge theorem is present with identical type text, namespace and `open` line | PASS. T′'s `Packed` also has `lg00_hamBounds_packed : checkHamBounds lg00Cert = true := lg00_hamBounds` (LG00's own theorem; my T′ bridge did not define it) |
| 3 | `Confinement/Theorem1.lean` against kamx-conf's `ec47bc7b` | PASS. The statement is unchanged; the two imports (`LG00B.<T>.Main` → `LG00.<T>.Packed`) and one docstring sentence differ |
| 4 | `RELEASE_MODULES.txt` (1,761 modules) | PASS. It contains no `LG00P`/`LG00B`/`LG00Packed` module, no landed `Low`/`Full`/`Gram`/`Torsion` module, no landed final stage (`Check`, `EnergyRes`, `Frame*`, `Invariance`, `InvRow*`, `Torsion`) and no `ConfCommon`. The `Final` modules kept are chain-free: sharp sites, `Embedding`, `Freq`, `HamClaim`/`HC_*`, `Static`, `Conf`, `Wit` |
| 5 | `LG00/<T>/Jet/**` against kamx-packed's `LG00P/<T>/Jet/**` (`v2-packed/.lake/v2-packed-prod/pkg`) after `\bLG00P\b → LG00` | PASS. The same 307 files per torus, all equal after the renaming |
| 6 | `Balls.T38` of TP, TPP and Box | PASS. `T38`'s statement `lg00Balls38 : lg00BR 7600 lg00BallAcc38 lg00Ops38 = some lg00BallAcc39` is identical to `lg00-app`'s (whose working-tree file is untracked). The halves chain: `T38a` takes ops `[0, 80)` to `lg00BN38_1 ++ acc38`, `T38b` the rest from 7680 to `lg00BN38_0 ++ (lg00BN38_1 ++ acc38)`; the build checks the composition |
| 7 | `RELEASE_MANIFEST.tsv` | PASS. All 1,764 files (771.9 MB) match their sha256 and size |

**Not covered (for after the build):**
- the elaborated identity of the release's statements with `lg00-app`'s. Compare `lg00_kamTorus`'s type with
  run18's olean (as AUDIT-V2-PACKED-JETROUTE-1 did), or rely on `Theorem1`'s use;
- the axioms (kamx-pk-gen's `~/kam-data/lg00-release/AxR.lean`).

## The elaborated-type comparison, ready for after the build (`scripts/packed/cons_expr_cmp.py`)

The script reads built oleans as data (`Lean.readModuleData`; nothing is imported, so modules declaring the same
names can be compared) and compares the declarations' types with `==` and `Expr.equal`, optionally after renaming
a namespace prefix. One `lean --run` process, about 1.3 CPU-s, under a 4 GB cap.

**Tested on 2026-11-01:**
- the T′ bridge `LG00B.TP.Main` against run18's `LG00/TP/Main.olean`: `lg00_kamTorus_packed` against
  `lg00_kamTorus`, and `lg00_kamTorusStatement_packed` against `lg00_kamTorusStatement`, are both `Expr.equal`;
- the control (`lg00_kamTorus` against `lg00_kamTorusStatement`) is unequal;
- kamx-pk-gen's `LG00P.TP.pk_kamTorus` against run18's `lg00_kamTorus` is unequal as is, and `Expr.equal` with
  `--rename=LG00P:LG00`. That is AUDIT-V2-PACKED-JETROUTE-1's finding, reproduced.

**After the release build** (`R` = the release's `applications/lg00/.lake/build/lib/lean`):
```
L=/home/scott/KAM-dev-worktrees/lg00-app/applications/lg00/.lake/build/lib/lean      # run18 (T′ only)
BR=/home/scott/KAM-dev-worktrees/v2-packed-cons/.lake/v2-packed-bridge/build/lib/lean
P=/home/scott/KAM-dev-worktrees/v2-packed-gen-int/.lake/lg00p/.lake/build/lib/lean
python3 -I scripts/packed/cons_expr_cmp.py \
  $R/LG00/TP/Main.olean:LG00.TP.lg00_kamTorus $L/LG00/TP/Main.olean:LG00.TP.lg00_kamTorus \
  $R/LG00/TP/Main.olean:LG00.TP.lg00_kamTorusStatement $L/LG00/TP/Main.olean:LG00.TP.lg00_kamTorusStatement \
  $R/LG00/TPP/Main.olean:LG00.TPP.lg00_kamTorus $BR/LG00B/TPP/Main.olean:LG00.TPP.lg00_kamTorus_packed \
  $R/LG00/TPP/Main.olean:LG00.TPP.lg00_kamTorusStatement $BR/LG00B/TPP/Main.olean:LG00.TPP.lg00_kamTorusStatement_packed
```
For T″, run18 built no `Main`. The reference is then the T″ bridge, whose types were elaborated from `lg00-app`'s
`TPP/Main.lean` text, verbatim (`LG00B.TPP.Check`).
