# Kernel replay of SJSU proofs

**Lean checked the million-year proof again from an empty kernel environment.** The [nine primary conclusions](../recorded/Through.lean.in) depend on the three standard axioms and 800 decisions by compiled Lean. The [region proof](../region/Region1000000.lean.in) adds a single check of both starting frames. Both results still trust the Lean compiler, C toolchain and runtime arithmetic. The [mathematical reduction](../../validated/SJSUFull/Schedule/Confinement.lean) uses only standard axioms.

There are two different checks a reader can make.

* **Replay the proof terms.** Check that the formal argument follows from its stated assumptions. [Lean's kernel replay](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Replay.lean#L84-L104) accepts axioms as declarations. It leaves the numerical decisions in the trusted base.
* **Repeat the numerical work.** Run the [recorded calculation](../recorded/README.md#independently-check-the-same-conclusion) on an independent machine and audit its results. The 800 successful blocks originally took 63.80 CPU hours. This is the way to check the arithmetic independently.

## The million-year replay

With the original Lean objects we ran `leanchecker -v --fresh SJSUNative.Region1000000`. That checks the region module, its million-year dependency and the imported library declarations under [Lean's replay rules](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Replay.lean#L175-L190). It passed in **35 minutes 41 seconds** on one worker. This tests the saved declarations using the same Lean kernel.

We also [exported the terms](https://github.com/leanprover/lean4/blob/v4.35.0/src/LeanExport/Basic.lean#L458-L474) for the twelve conclusions with their dependencies. Using [`leanchecker --from-export`](https://github.com/leanprover/lean4/blob/v4.35.0/src/LeanChecker.lean#L53-L97) makes this replay independent of the KAM-dev build. The [record](record.json) gives the measured times, digests and exact export command. The runs below include checking fingerprints and assumption names. The durations depend on the machine.

| Scope | Last declaration, relative to `SJSUNative` | Total theorem declarations | Compiled decisions | Wall time |
|---|---|---:|---:|---:|
| `decision` | `Through1000000.completed` | 2,744 | 800 | 1.74 s |
| `motion` | `Through1000000.separation` | 38,263 | 800 | 87.73 s |
| `region` | `Region1000000.volume` | 39,777 | 801 | 105.70 s |

The theorem counts include library dependencies. The first row checks the proof of `SJSUSchedule.Million.test 400 = true`, the second includes all nine main results and the last includes all twelve. The separate archive `SJSU-lean-kernel.tar.gz` is 60,141,214 bytes. Its SHA-256 is

```text
c0d10bda3cb57ff82a9afea8b4ca3b4abd7517b4050476428717a114eb51b15e
```

The archive is held separately from Git. If you have it, verify the digest above, then use an installed Lean 4.35.0 and Python 3.10 or later on Linux.

```sh
set -e
tar xzf SJSU-lean-kernel.tar.gz
cd SJSU-lean-kernel
sha256sum --check SHA256SUMS
python3 -I check.py motion --leanchecker "$(elan which leanchecker)"
```

A fresh extraction passed the `motion` check in 94.91 seconds. Change `motion` to `decision` or `region` to select a different stopping point. To reproduce the result from public sources without this archive, see [how to keep terms on a new run](#keep-the-proof-terms-on-a-new-run). A new job tree gives [different names](../recorded/README.md#independently-check-the-same-conclusion) to its compiler assumptions.

## What do the 800 assumptions say?

The public [Lean inspector](../SJSUNative/InspectDecisions.lean) uses one 4.17 MB file from the proof package, `1-decision.ndjson.gz`. It checks all 800 propositions in the [historical run](../recorded/README.md). Each one asserts that the compiled decision of a particular block equality was true. The inspector constructs the expected Lean expression for each direction and index. It checks both the type of the assumption and the term deriving the block equality from it. It also checks the actual input strings against both [public tables](../../validated/SJSUFull/Schedule/Input.lean) and the statement `SJSUSchedule.Million.test 400 = true`.

| Indices each way | Function in the proposition | Decisions both ways |
|---|---|---:|
| 0–13 | `SJSUTaylor.checkBlock` | 28 |
| 14–15 | `SJSUFlex.Adaptive.checkBlock` | 4 |
| 16–399 | `SJSUColumns.checkBlock` | 768 |

From `applications/sjsu/native`, set `segment` to the path of that file. The [command](decisions.py) first checks the compressed and uncompressed bytes against the original [fingerprints](record.json). It builds the inspector using `lean` and `leanc` from the pinned 4.35.0 toolchain. This takes about 120 MB of temporary space on Linux.

```sh
python3 -I kernel/decisions.py "$segment"
```

This first command compares expressions only. With [the application built](../../validated/README.md#build-and-audit), use the next command to check those terms against the local definitions of the equations and the proof of the [mathematical implications](../../validated/SJSUFull/Schedule/Confinement.lean).

```sh
python3 -I kernel/decisions.py "$segment" --project
```

The local build supplies every declaration already present in `SJSUFull.Schedule.Confinement` and its imports. Lean compares the three standard assumptions, the [test](../../validated/SJSUFull/Schedule/Input.lean#L29-L32), tables and three block checkers. It accounts for [metadata and let expressions](https://github.com/leanprover/lean4/blob/v4.35.0/src/LeanExport/Basic.lean#L147-L170) in the export format. It checks the remaining 2,466 declarations with [kernel replay](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Replay.lean#L164-L192). The only new definitions are the six historical table and decoder definitions. The kernel confirms that the two decoded inputs agree with the local ones.

The command then applies the four local theorems `exactOrbit`, `physical`, `canonical` and `noCrossing` to the checked equality. It checks each resulting term in memory. All five dependency lists had exactly the three standard axioms and the same 800 compiled decisions. The arithmetic remains trusted. This check is relative to the installed library. The [separate replay above](#the-million-year-replay) checks all nine historical conclusions from an empty kernel environment.

[In one trial](decisions.json), inspection took 2.59 seconds and the full command with `--project` took 11.61 seconds using 6.2 GiB peak memory. Those times include compiling the inspector and exclude building the mathematical library. The [negative tests](test_decisions.py) also checked rejection of changed directions, indices, definitions, tables and proof terms. Run them with `python3 -I kernel/test_decisions.py "$segment" --project`.

## Keep the proof terms on a new run

The ordinary worker saves the public Lean interface for each job. Exporting the full terms also requires the server and private parts of that object. The optional [capture program](capture.py) uses the same planner, generator, Lean compiler and checks as the standard jobs. It saves the additional parts in the job directory before publishing the directory atomically. Use a fresh plan for this mode, with the same checkout, toolchain, engine and paths on all nodes. The existing allocation and prefix-copy commands handle public interfaces only. They do not carry the extra parts.

From `applications/sjsu/native`, [prepare the engine](../README.md#start-with-a-short-test) and set `work` as in those instructions. For a test with C or Rust proposals, use an engine [built with those options](../rust/README.md). Run `python3 -I kernel/test.py` for offline tests. The next command **builds a short proof**, exercises a Slurm script with simulated ranks, replays a block, exports two different joins and the full result, and checks rejection of a deliberately corrupted theorem. It took a few minutes on one worker.

```sh
python3 -I kernel/test.py --engine "$work/rust" --full
```

For the fixed million-year calculation, prepare a plan and generate a script. These commands do not start a job.

```sh
run="$work/with-terms"
python3 -I sjsu.py prepare --engine "$work/engine" --out "$run" --million-years 1 --pieces 400
python3 -I kernel/capture.py script --out "$run" --workers 256 --per-node 32 > "$work/terms.sh"
bash -n "$work/terms.sh"
```

Review the worker counts, memory and shared scratch requirements. Run the script inside a Slurm allocation. For a single job use `python3 -I kernel/capture.py job --out "$run" --stage 0 --id 0`. Only use this worker throughout the plan. It rejects existing jobs that lack the additional parts. An ordinary `sjsu.py audit` still works. The last stage checks the whole tree and the extra files. These commands audit a completed run and inspect the first job separately.

```sh
python3 -I kernel/capture.py audit --out "$run"
python3 -I kernel/block.py --out "$run" --id 0
```

[The block checker](block.py) restores one block and uses `leanchecker` on its declarations relative to its imports. The optional `--fresh` also replays the imports and can be much slower. To regenerate and verify the private files one at a time for the whole plan, add `--restore` to the audit. The latter is a serial pass and incurs proposal generation costs.

## Export and verify

Export all the claims of the final module with the following command. The export can be large. Read the storage notes below before using this for long plans with external proposals.

```sh
python3 -I kernel/export.py --out "$run" --dest "$work/terms-export"
```

Keep the printed `receipt` digest separately. It identifies the source, report and proof export for this job tree. Use `--first-only` to select the first reported declaration, or `--stage 1 --id 0` to select one joined subtree. A subtree establishes only that part of the proof. [The exporter](export.py) verifies the selected jobs and the dependencies of their conclusions, restores the private objects and checks the exported axioms against the original reports.

On another machine, take a trusted copy of [the verifier](verify.py), the export directory and the expected digest. Let `receipt` be that digest. In a directory with the matching Lean 4.35.0 toolchain, run

```sh
python3 -I kernel/verify.py --bundle "$work/terms-export" --receipt "$receipt" \
    --leanchecker "$(elan which leanchecker)"
```

This check needs Python and Lean. The verifier derives the expected compiler names from the interval and checks the selected declarations, printed assumptions and export fingerprints. Omitting `--leanchecker` inspects the data only. Review the proposition and inputs before relying on an unfamiliar proof. As with the regular audit, the producing system and stored job records must be trusted. Fingerprints help detect changed data and do not authenticate an unknown producer.

## What is stored

External proposal jobs include the proposal as a literal in the private object. [The storage code](private.py) locates the literal, checks its entire digest and compresses the remaining bytes. It retains the offset, size, proposal digest and original object digest. At replay it regenerates the proposal with the pinned engine and checks the digest of the complete restored object before Lean reads it. Direct jobs have no proposal to remove.

On a **single 2,500-year forward job** at the 100-million-year settings, the private object occupied 783,152,752 bytes including a 782,420,600-byte proposal. All the extra files together took **188,073 bytes**. The public interface, Lean source and report were identical to the earlier ordinary job. Regeneration and replay of the block relative to its imports took 26.47 seconds. At that storage rate the 80,000 blocks would require about 15 GB of extra files, plus ordinary records, joins and filesystem overhead. This estimate concerns storage between jobs.

**Budget separately for restoration and export.** [The exporter](export.py) restores every selected private object in scratch at once, and the exported terms contain all the proposal literals. For the 80,000-block example, a single complete export could need over 62 TB for restored files alone. Start with one block or a small subtree. The historical million-year proof generated coefficients within Lean and has no such external literals.

In the 1.5-year trial we checked three direct and three Rust/C-assisted blocks plus five joins. The compressed records restored all eleven objects. The resulting exports were byte-identical to those produced by retaining the private files in full. Full-scale cluster export has not been tested.
