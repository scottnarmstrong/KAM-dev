# Recorded SJSU proof

The recorded Lean proof covers **±500,000 years** in the planar unaveraged model. Open [the final Lean source](Through.lean.in) to see the conclusions and every hypothesis. See [SJSU HQ](../../../../docs/SJSU.md) for what the model includes and excludes.

The calculation used **400 compiled decisions**, one for each 2,500-year block. Each of the 4 final `#print axioms` reports contained exactly those decisions plus `propext`, `Classical.choice` and `Quot.sound`. This trusts compiled evaluation. The [mathematical reduction](../../validated/SJSUFull/Schedule/Confinement.lean) uses just the standard axioms.

## Inspect the record

From `applications/sjsu/native`, choose a new directory outside the checkout. The following commands need only Python 3.10 or later.

```sh
python3 -I recorded/reconstruct.py
python3 -I recorded/reconstruct.py --list
python3 -I recorded/reconstruct.py --out /scratch/new-sjsu-sources --report > /scratch/axioms.txt
```

[The receipt](receipt.json) lists SHA-256 digests of the source files, exact inputs, project dependencies, compiler assumption list and original final Lean output. Use `--list` to reconstruct the compiler assumptions and `--report` to reconstruct Lean's original output. It neither executes Lean nor authenticates the computation. A reader who wants to verify the result independently must **run the proof**.

The saved final module uses generated imports, so its filename here ends in `.lean.in`. Its complete name in the source tree is `SJSUNative/Through500000.lean`. The two [checkpoint tables](../../validated/SJSUFull/Schedule/Input.lean) are the same as those in the repository. The original source used shorter library names. The reconstruction supplies the corresponding imports and three small re-exports. An additional Lean proof by `rfl` identifies the old and current decoded tables.

The original checks used the fixed polynomial degree at indices 0–13, the first adaptive checker at 14–15 and the column checker from index 16 in both directions. The first joins import these block proofs and establish the public [range statements](../../validated/SJSUFull/Schedule/Range.lean). Higher joins and the final module are exactly the ones produced by [the public generator](../million.py).

## Independently check the same conclusion

First [build the engine and run the short test](../README.md#start-with-a-short-test). The current driver selects the checker for each index using the [public schedule](../../validated/SJSUFull/Schedule/Run.lean). The new block proofs live directly in `SJSUNative`, so the compiled decisions have different names. Completing the jobs below proves the same statement on the same input bytes.

```sh
set -e
run="$work/recorded"
python3 -I sjsu.py prepare --engine "$work/engine" --out "$run" --million-years 1 --pieces 200
python3 -I sjsu.py source --out "$run" --stage 3 --id 0 > "$work/Through.lean"
cmp recorded/Through.lean.in "$work/Through.lean"
python3 -I slurm.py --out "$run" --capacity 1000 --throttle 64 > "$work/recorded.sh"
```

These commands only prepare and compare the sources. Review the [cluster instructions](../README.md#prepare-a-longer-run), then run the generated script at your site. After all jobs finish, run `python3 -I sjsu.py audit --out "$run"`. Inspect the final axiom reports and the number of completed pieces. The recorded block checks took 33.49 CPU hours on the test machine, excluding engine compilation, joins and retries.
