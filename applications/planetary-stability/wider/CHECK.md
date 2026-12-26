# Checking the wider ten-body result

[What the proof says](WIDER.md) · [Lean statement](SS9Wide/Result.lean) · [Original kit](../million/kit/README.md)

Run these commands from `applications/planetary-stability/wider`.
Use x86-64 Linux, Python 3.11 or newer, Git, elan, Lean 4.35.0 and the
[existing dependency setup](../formal/README.md#dependencies-and-cost).
Set `SS9_PACKAGES` to the absolute directory containing the built Mathlib
checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679` and its siblings.
Set `SCRATCH` to a writable directory outside the repository and the kit.
Each invocation of the checker creates a new subdirectory for build results.
It uses one Lean thread and launches no integration or cluster jobs.

## With the production kit

Use the original unpacked kit from the million-year finish. Set `KIT` to
the directory containing `engine` and `work`. Run on a machine with
enough space to load the proof files and write two large assumption logs.

```sh
: "${SS9_PACKAGES:?}" "${KIT:?}" "${SCRATCH:?}"
python3 -B check.py --kit "$KIT" --preflight
nice -n 16 python3 -B check.py --kit "$KIT" --output "$SCRATCH"
```

The two required files under `$KIT/work/certified1000000/` are

- `LongFrom0To19200000/LongFrom0To19200000.olean`
- `LongFrom19200000To128000000/LongFrom19200000To128000000.olean`

The program also accepts those two filenames directly in that directory.
It compares their SHA-256 digests and the pinned engine with the
[receipt](tests/published-record.json) from [the production run](https://github.com/zkomargo/KAM-dev/blob/7cf6caf6722f980b0e721102595a431e915a4a8c/applications/planetary-stability/cluster/results/1000000/record.json).
These are the roots of the two separate legs. The old final theorem by
itself only exposes the smaller radius.

After the generic checks below, Lean compiles [LongRelaxed.lean](LongRelaxed.lean)
with the two roots, then [imports it in another process](tests/ImportLongRelaxed.lean).
The checker requires the usual three axioms and exactly one distinct
compiled decision per year in each of the two printed lists. The annual
names specify the start and end ticks, 128 ticks per year. Unknown or
duplicate assumptions and missing years fail the check. It never loads
the numerical evaluator or repeats any annual test. This is an application
of the stored proofs, with their original trust assumptions. A fresh audit
of all the production records is a separate procedure.

**Success requires** exit status zero, the message
`Applied and re-imported the two original roots. All annual assumptions matched.`
and a new `record.json` with `production_roots_applied` set to `true`.
Preflight checks inputs only. This branch of the checker awaits a run
with the actual cluster objects. The public receipts alone cannot run it.

## With the public sources

To build the 125 required SS9 and SS9L modules without linking the numerical
evaluator, run the first command once. An existing matching build also works.

```sh
: "${SS9_PACKAGES:?}" "${SCRATCH:?}"
nice -n 16 python3 -B ../formal/build.py solar SS9L.SizeResult
python3 -B tests/test_checker.py
python3 -B check.py --formal ../formal --preflight
nice -n 16 python3 -B check.py --formal ../formal --output "$SCRATCH"
```

The [driver](check.py) checks the source fingerprints in
[prerequisites.json](tests/prerequisites.json) and uses the installed
prerequisite objects, checking their build records when available.
It builds the new modules in dependency order. [Implication.lean](tests/Implication.lean)
takes the two path statements as hypotheses, uses the production step
counts and checks that the seam follows by definitional equality.
[ImportImplication.lean](tests/ImportImplication.lean) imports the result afresh.
This route checks the implication with the three standard axioms only.
It always writes `production_roots_applied` as `false`.
See [the assumption log](evidence/implication.txt) and
[the build record](evidence/generic.json). The latter includes source,
output and log hashes and observed times for the new modules only.

## Regenerating the integer proposals

This optional check needs Python's `mpmath` package. Work in a scratch
copy. The generators write Lean files under `SS9Wide` in their working
directory. They are outside the proof's trust boundary.

```sh
: "${SCRATCH:?}"
APP=$(cd .. && pwd)
TRIAL=$(mktemp -d "$SCRATCH/ss9-proposals-XXXXXXXX")
cp -R tools SS9Wide "$TRIAL/"
(
  cd "$TRIAL"
  python3 -B tools/certificate.py "$APP/formal"
  python3 -B tools/profile.py "$APP/formal"
)
diff -ru SS9Wide "$TRIAL/SS9Wide"
```

The stored widths in [widths.json](tools/widths.json) make this reproducible.
An optional second argument `propose` to `profile.py` runs a NumPy search
for other widths and rewrites that file. Any altered proposal requires a
fresh Lean check. Arithmetic in the generated proofs uses kernel reduction.
