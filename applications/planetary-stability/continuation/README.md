# Reproducing the external interval calculation

These programs take the spatial Newtonian [ten-body initial data](../inputs/model.json)
from the epoch through successive parts of one orbit. Start with the
[summary of what was checked](../reports/README.md). For the proof with
compiled Lean decisions, see [the separate Lean procedure](../formal/README.md).
The external integrations supply trial data to that procedure. The CPU estimate
in [ZOHAR.md](../ZOHAR.md) charges for the saved inputs still needed.

## What the external calculation checks

* [first.py](first.py) starts at JD 2440400.5 with exact decimal input and
  [the initial frame](../inputs/frame.txt). The state contains 27 relative
  positions and 27 relative velocities. The frame is a 54 by 54 matrix that
  transports perturbations. The [first solver](../validate/driver.cpp) uses
  degrees 66 and 36 for the position and frame expansions. One tick is
  1/128 Julian year. If necessary, one tick becomes two half steps.
* [extend.py](extend.py) continues from a dated checkpoint. It can change the
  frame while keeping the same physical state. The adaptive solver tries
  shorter coefficient lists. The [two-thread version](dual/build.py) can
  compute an anticipated next step while checking the current frame. The
  [comparison test](dual/compare.py) checks it against the serial solver.
* [chain.py](chain.py) checks contiguous dates, the epoch, endpoints,
  frame transitions, duration, step counts, annual records, size bounds and
  the accumulated error comparison. With `--production` it also checks the
  recorded inputs, executables and exit statuses. See the [mathematical
  argument](../notes/validation.pdf), [integrated estimates](../validate/integrated.py)
  and [comparison code](../validate/correlated.py). Its success relies on
  the external implementations and their numerical bounds.
* [summary.py](summary.py) computes the orbit bounds, separations,
  Jacobi elements, resonance and other consequences. It uses the `mean`
  comparison at radius $10^{-27}$ in the scaled variables. A single uniform
  estimate failed at 200,000 years. The sharper comparison uses the separate
  measured bounds on consecutive blocks. Exact results are in `exact/`.
  The corresponding decimal files are for reading.
* [radial.py](radial.py) resolves how often Neptune and Pluto exchange
  their order by distance from the Sun. If the squared radius difference
  has a zero and a stationary point during one year, the program verifies
  positive curvature throughout that year. Endpoint signs, slopes and
  curvature bounds then test for additional pairs of zeros. The global
  absolute upper bound and the local upper bound are both valid in this
  case. Taking their minimum also handles short tests in which the global
  estimate is tighter. The summary alone records a lower bound. Read
  `transverse_roots` and `unresolved_intervals` in the radial result for
  the separate count.
* [horizon.py](horizon.py) tests possible future allowances **conditional**
  on supplied bounds holding in future years. It cannot certify future
  trajectories or predict CPU time.

A saved node gives the state and frame at one time. The interval argument
also needs the step and block estimates. The Lean proof requires the full
annual witnesses and their consistency. A snapshot of a late state cannot
stand in for any of the earlier years.

## Short test

Use Bash in a clean copy of `applications/planetary-stability` on a Linux
machine with AVX-512 IFMA, GCC with C++20, Python 3.11+ with NumPy and
mpmath, GNU time and util-linux. The build uses native instructions. Keep
the executables on a compatible CPU. No network access or scheduler
submission is involved. Start with fresh output directories. The build
and short tests should take on the order of a minute of CPU time.

```sh
set -eu
export LC_ALL=C OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
bash continuation/build.sh
python3 -B continuation/first.py results/test-main 5
python3 -B continuation/test_chain.py
python3 -B continuation/test_radial.py
python3 -B continuation/test_horizon.py
python3 -B continuation/chain.py results/test-main --rho 1e-27
python3 -B continuation/sections.py results/test-main --all
python3 -B validate/replay.py results/test-main --all
python3 -B continuation/radial.py results/test-main --out audit/small-radial
python3 -B continuation/radial.py results/test-main --out audit/small-radial --recheck
```

The first five years use annual output. The chain test adds one year with
the adaptive solver and a seventh year with a frame change. It also checks
rejection of damaged records. The other tests cover curvature, hidden
crossings and conditional continuation bounds. The experimental seventh
year changes the frame just to exercise the code.

## Check the first saved interval

The following example uses production output every 25 years, with a saved
state and frame every 250 years. It takes several CPU-minutes. The output
directory is separate from the long example.

```sh
python3 -B continuation/first.py results/example 250
python3 -B continuation/dual/compare.py results/example/t250.bin --years 2
python3 -B continuation/radial.py results/example --production --out audit/radial250
python3 -B continuation/radial.py results/example --production --out audit/radial250 --recheck
python3 -B continuation/summary.py results/example --production --out audit/report250 --tape audit/tape250
sha256sum --quiet -c audit/report250/inputs.sha256
sha256sum --quiet -c audit/report250/outputs.sha256
python3 -B million/checkpoints.py build/compare-inputs
cmp results/example/t250.bin build/compare-inputs/early/t250.bin
```

## Rebuild the longer run

These are expensive steps. The first 200,000 years alone require about a
day or more on this class of CPU. The `--dual` option uses two threads
during the adaptive extensions. The production scripts check the input
manifests. Keep the sources and executables unchanged during the run.
For existing inputs, skip regeneration and check their manifests.

```sh
python3 -B continuation/first.py results/main 125000
python3 -B continuation/extend.py results/main/t125000.bin 25000 results/to150000 --dual
python3 -B continuation/extend.py results/to150000/t150000.bin 50000 results/to200000 \
  --dual --basis inputs/b1000000.txt
parts=(results/main results/to150000 results/to200000)
python3 -B continuation/summary.py "${parts[@]}" --production --rho 1e-27 \
  --out audit/report200000 --tape audit/tape200000
python3 -B continuation/radial.py "${parts[@]}" --production --out audit/radial200000
python3 -B continuation/radial.py "${parts[@]}" --production --out audit/radial200000 --recheck
sha256sum --quiet -c audit/report200000/inputs.sha256
sha256sum --quiet -c audit/report200000/outputs.sha256
cmp audit/report200000/summary.json reports/external-200000.json
cmp audit/radial200000/summary.json reports/radial-200000.json
```

At year 150,000 there are two files. The unchanged state is checked byte
by byte. [rebase.py](../validate/rebase.py) recomputes the change of frame
from [the basis data](../inputs/b1000000.txt). The [Lean calculation](../formal/SS9/Join150.lean)
checks the interface inequalities in its own arithmetic.

The [170,000-year record](../reports/external-170000.json) is a prefix
of the run through year 200,000. [freeze.py](freeze.py) keeps the original
target and leaves the end marker absent. This explains `complete: false`.
The prefix has 21,922,591 accepted steps and 1,254 transverse exchanges.
The [completed run](../reports/external-200000.json) has 25,763,427 accepted
steps and [1,462 exchanges](../reports/radial-200000.json).

```sh
python3 -B continuation/freeze.py "${parts[@]}" --through 170000 --out audit/at170000
python3 -B continuation/freeze.py "${parts[@]}" --through 170000 --out audit/at170000 --recheck
early=(results/main results/to150000 audit/at170000)
python3 -B continuation/summary.py "${early[@]}" --prefix --rho 1e-27 \
  --out audit/report170000 --tape audit/tape170000
python3 -B continuation/radial.py "${early[@]}" --prefix --out audit/radial170000
cmp audit/report170000/summary.json reports/external-170000.json
cmp audit/radial170000/summary.json reports/radial-170000.json
```

For the optional [closest-approach calculation](../reports/closest-200000.json),
[closest.py](closest.py) first selects the required intervals. With
`--extract` it builds a tracing solver, replays these intervals and
refines the minimum. Keep the generated files for the second command.

```sh
python3 -B continuation/closest.py "${parts[@]}" --production --dir audit/closest --extract
python3 -B continuation/closest.py "${parts[@]}" --production --dir audit/closest --exact
```

## Continue the external calculation to 250,000 years

See the [comparison with the published code](../reports/external/README.md)
and the [closest approach](../reports/external/minimum/README.md) for
additional checks and exact results.

Keep the three complete directories above. The fourth segment starts
from the exact ending checkpoint at year 200,000, in the second frame.
It needs two threads with `--dual` and several more hours. Use a fresh
destination. The commands below run the comparisons with production
checks of the inputs, builds and process exits.

```sh
python3 -B continuation/extend.py results/to200000/t200000.bin 50000 results/to250000 --dual
parts=(results/main results/to150000 results/to200000 results/to250000)
python3 -B continuation/chain.py "${parts[@]}" --production --rho 1e-27 --method mean
python3 -B continuation/summary.py "${parts[@]}" --production --rho 1e-27 \
  --out audit/report250000 --tape audit/tape250000
python3 -B continuation/radial.py "${parts[@]}" --production --rho 1e-27 --out audit/radial250000
python3 -B continuation/radial.py "${parts[@]}" --production --rho 1e-27 --out audit/radial250000 --recheck
python3 -B continuation/horizon.py "${parts[@]}" --production --out audit/horizon250000
for d in audit/report250000 audit/radial250000 audit/horizon250000 audit/tape250000
do
  sha256sum --quiet -c "$d/inputs.sha256"
  sha256sum --quiet -c "$d/outputs.sha256"
done
cmp audit/report250000/summary.json reports/external-250000.json
cmp audit/radial250000/summary.json reports/radial-250000.json
cmp audit/horizon250000/summary.json reports/horizon-250000.json
cmp audit/report250000/exact/summary.json reports/external/exact/report-250000-summary.json
cmp audit/radial250000/exact/result.json reports/radial-250000-full.json
```

The commands compare the summaries with the reference build. If the
compiler or platform changes, compare numerical fields and digests
separately. The [comparison across builds](../ZOHAR.md#4-the-serial-generator-can-limit-elapsed-time)
explains a source of differences in floating-point diagnostics. A
different checkpoint fails the [input check](../million/checkpoints.py).

The [four integration records](../reports/integration-250000.json) end
at year 250,000. The [horizon calculation](../reports/horizon-250000.json)
considers hypotheses for later steps. It certifies no further motion.
For the [Lean checks of all 10,000 block summaries](../reports/ledger/README.md)
one can start with the published compressed text. Reconstructing the
full set of input checkpoints requires the original archive or
[regeneration](../formal/README.md#preparing-all-the-starting-points).
