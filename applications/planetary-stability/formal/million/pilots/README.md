# Tests of the ten-body proof method

The [main estimate](../../../ZOHAR.md) prices the work of producing an
unbroken interval proof from the epoch. This directory also contains tests
of the proposed inputs, error margins and consequences of such a proof.
The [reports](../../../reports/README.md) distinguish their conclusions.

## Ten thousand independent short proofs

For every tested input, Lean proves [Safe](TrialPoints.lean). For **each**
initial point in the box of radius $10^{-32}$ about the encoded state in
the model's scaled coordinates, the [distance and semimajor-axis
conclusions](../../../README.md#the-ten-body-claim) hold over the next
**1/128 Julian year**. Each statement starts its own clock at zero.

| Source of starting states | Number | Accepted steps | Compiled decisions |
|---|---:|---:|---:|
| Dates 0, 250, …, 1,000,000 | 4,001 | 4,016 | 63 |
| Additional dates selected from the variational survey | 5,999 | 6,223 | 94 |
| **Total** | **10,000** | **10,239** | **157** |

Of the 10,000 ticks, 239 required two half steps. The first 600 grid
inputs are from the external interval archive through 149,750. The other
3,401 grid inputs and the 5,999 additional inputs are rounded numerical
states from the [second survey](../../../million/README.md). [stress.py](../../../million/stress.py)
retains the saved dates and selected extrema within time windows and
over the full run. It removes duplicate dates. Dates label the sources
of the states. In particular, the last grid case starts at the state
**labelled** year one million. The numerical generator uses a temporary
earlier clock for that one proposal because it has an upper date limit.
The equations are autonomous and the statement uses the original state.

The [regular result](../../../reports/trials/RegularTrials-statement.txt)
also proves grid coverage. The [other result](../../../reports/trials/EventTrials-statement.txt)
applies to all entries of the second list. [pilots.py](pilots.py) checks
the public input on the left of each interval and the physical tests
on its one or two steps. The inputs are not joined across time.
Even a successful grid leaves almost 250 years to prove between adjacent
dates. These cases are correlated and deliberately selected. Their pass
rate cannot be interpreted as a confidence level for 128 million ticks.

The [input index](../../../reports/trials/manifest.json) lists dates in
ticks and hashes of the starting states. The [batch index](../../../reports/trials/batches.json)
gives the subdivision dates, module digests and resource readings.
The [final report](../../../reports/trials/summary.json) and
[replay](../../../reports/trials/replay.json) identify the conclusions.
Both [grid](../../../reports/trials/RegularTrials-assumptions.txt) and
[additional](../../../reports/trials/EventTrials-assumptions.txt)
assumption logs include one compiled decision per batch of at most 64 cases.
The second pass regenerates proposals, reads saved proof objects and
checks the import. Recomputing the Lean decisions requires fresh output
directories. The original manifest identifies the historical driver
and engine. The distributed driver takes an explicit directory of
checkpoints and records the digest of the published index. These metadata
and compiler output hashes can differ between builds.

## Prerequisites for reproducing the tests

Start in `applications/planetary-stability` and follow the
[Lean instructions](../../README.md#reproduce-the-three-timings) through
the creation of `"$work/engine"`. Keep `SS9_PACKAGES` exported in the
shell that runs these tests. The copied engine checks the exact
Mathlib checkout and does not include that checkout. Build `pilots`
as well. For the long
experiments, use the [two numerical runs](../../../million/README.md#repeat-both-long-integrations)
with the variables in that example. Use the same shell to retain `p` and
`work`. Some tests also require the [integer checkpoints](../../README.md#preparing-all-the-starting-points)
in `"$work/inputs"`. A cold generation through 200,000 years takes about
23 CPU-hours. Skip this step if the inputs have been restored and audited.

```sh
set -eu
test -d "${SS9_PACKAGES:?set the directory of the built Lean packages}/mathlib"
export SS9_PACKAGES OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1
python3 -B formal/build.py pilots
t=formal/million/pilots
engine="$work/engine"
checkpoints="$work/inputs"
out="$work/trials"
mkdir "$out"
```

For the grid and additional cases above, allow several GB of temporary
storage and about two CPU-hours after the inputs have been prepared.

```sh
python3 -B million/checkpoints.py "$checkpoints" --audit 200000
args=("$engine" "$out/samples" --annual 150000 --inputs "$checkpoints" --points "$p/long-cases")
python3 -B "$t/pilots.py" "${args[@]}"
python3 -B "$t/pilots.py" "${args[@]}" --audit --replay
```

For a quicker test of archived points with the second frame, use the
201 files from 150,000 through 200,000. [pressure.py](pressure.py)
checks the records first. It computes initial ratios for all the inputs
and evaluates the detailed numerical tests on a selection close to the
limits. The [ratios](Margins.lean) are diagnostics. They have no role in
accepting the theorem.

```sh
args=("$engine" "$out/archive" --annual 200000 --start 150000 --inputs "$checkpoints")
python3 -B "$t/pilots.py" "${args[@]}"
python3 -B "$t/pilots.py" "${args[@]}" --audit --replay
python3 -B "$t/pressure.py" "$engine" "$out/archive" "$out/ratios" \
  --annual 200000 --start 150000 --inputs "$checkpoints"
```

### Repeating the checks near the tested limits

For the larger test, first complete the 10,000 local cases above.
The following command scans every starting state and reruns the detailed
checks on a subset. Its selection includes all subdivided cases, selected
extrema and the largest sampled inverse norms. The reported numbers
are ratios of integer bounds. The choice of the eight largest inverse
norms for this diagnostic uses numerical rankings.

```sh
python3 -B "$t/pressure.py" "$engine" "$out/samples" "$out/ratios-long" \
  --annual 150000 --inputs "$checkpoints" --points "$p/long-cases"
```

The [published run](../../../reports/trials/diagnostic-summary.json)
used the archived loader matching the original 10,000-case manifest.
The [detailed program](Margins.lean) recomputed 659 steps on 420
inputs, including all 239 cases that needed subdivision. The largest
entry ratio for the axis test over all 10,000 starts was about 0.640 for
Pluto at year 874,433.34. The [comparison table](../../../reports/README.md#which-tests-came-closest-to-their-limits)
lists several other checks.

The [upper and lower squared-distance tests](../../../reports/trials/diagnostic-summary.json)
were closest to their limits near years 958,614 and 959,101. A separate
experiment takes the 250-year checkpoints preceding those dates,
advances the proposal to the start of the corresponding year, and
proves an entire year in Lean. It also tests the largest entry ratios
for the initial frame and for the axis test. Each local theorem applies
to a new initial box. When the proposal advances from the preceding
checkpoint, its state can differ from the original numerical sample at
that date. This is a way to test difficult epochs, without a claim that
the two trajectories coincide.

Use fresh output paths. Only the [selected inputs](../../../million/seeds/manifest.json)
are needed. The first call of `all` includes the time to reconstruct
the starting point. The `check` call reads the existing proof files
and checks the result of a fresh import.

```sh
grid="$engine/formal/million/grid.py"
for y in 149750 874433 958614 959101
do
  side=independent
  if [ "$y" = 149750 ]; then side=early; fi
  python3 -B "$grid" plan "$out/y$y" --start "$((128*y))" --stop "$((128*(y+1)))" \
      --inputs "$checkpoints/$side"
  python3 -B "$grid" all "$out/y$y"
  for action in conclude check
  do
    python3 -B "$grid" "$action" "$out/y$y" --local --out "$out/result$y"
  done
done
```

## What the two numerical files can establish in Lean

The programs decode the reported binary64 numbers exactly as rationals.
A proof about these numbers controls the contents of the files. A separate
argument would be needed to bound the difference from a Newtonian solution.

| Test | Inputs | Meaning of success |
|---|---|---|
| [guard.py](guard.py) | 40,000 consecutive 25-year summaries of the direct run | Tested distance and axis bounds, including an extra 0.005 AU distance margin, and an exact sum of the recorded radial changes. |
| [survey_limits.py](survey_limits.py) | 34,000 consecutive 25-year summaries of the variational run | Distance and axis tests, bounds on the reported frames, and the number of blocks that would fail a 20% increase of the inverse norm. |
| [agreement.py](agreement.py) | Samples at every common five-year date and the lists of radial changes | Componentwise discrepancies between the two recorded motions, matching signs and nested time intervals. The original [external event list](../../../reports/radial-200000-full.json) covers 200,000 years. A [second test](../../../reports/radial-250000-full.json) extends the comparison through 250,000. |
| [yearly.py](yearly.py) | 1,000,001 annual samples in the direct run | A test at each date, with 4,210 changes of sign between adjacent dates. It also exercises the cost of importing a very long list of compiled decisions. |

Use the same variables as above. The option `--controls` runs additional
small tests. The audit reads saved files and checks the final import.

```sh
args=("$engine" "$p/full" "$out/direct")
python3 -B "$t/guard.py" "${args[@]}" --controls
python3 -B "$t/guard.py" "${args[@]}" --audit
args=("$engine" "$p/long" "$out/limits")
python3 -B "$t/survey_limits.py" "${args[@]}" --controls
python3 -B "$t/survey_limits.py" "${args[@]}" --audit
args=("$engine" "$p/full" "$p/long" "$out/comparison")
python3 -B "$t/agreement.py" "${args[@]}" --controls
python3 -B "$t/agreement.py" "${args[@]}" --audit
```

The annual test is optional and slower. It checks a separate decision
for each transition in the sampled data. A million sampled transitions
and a million certified years are different claims. The second requires
all the continuous motion tests, as described in the
[proof guide](../../README.md#what-success-would-mean).

```sh
args=("$engine" "$p/full" "$out/annual")
python3 -B "$t/yearly.py" "${args[@]}" --group 2500 --controls
python3 -B "$t/yearly.py" "${args[@]}" --group 2500 --audit
```

The [fresh run](../../../reports/survey/annual/default.json) took
5,617.99 CPU-seconds to compile the table and 25.68 for the second
command. To compare the [generated sources](yearly_sources.py) and
[assumption reports](yearly_assumptions.py) against those records
without a simulation, run the following from the application directory.
The two scripts use Python 3.10+ and its standard library.

```sh
python3 -B formal/million/pilots/yearly_sources.py
python3 -B formal/million/pilots/yearly_assumptions.py
```

These comparisons check the recorded hashes. The two commands with
`yearly.py` above are the ones that run Lean.

### Recheck the event lists without repeating a simulation

The full comparison above uses the archived interval calculation
through year 200,000. For the [extended comparison](../../../reports/survey/agreement/extended/events-statement.txt)
replace `"$out/comparison"` with `"$out/extended"` and add `--year 250000`
to both commands for `agreement.py`. Only the event table changes.
The extension reused the 69 groups of state proofs, verified their
inputs, rebuilt the event proof and the state assembly and imported
both results again in separate Lean processes.

You can also repeat the event proof **by itself**, without generating
either long trajectory. We supply the [direct list](../../../reports/survey/annual/ticks.jsonl)
and [variational list](../../../reports/survey/agreement/switches.jsonl)
as JSON lines. Each entry is an end tick and the two differences
of squared solar distances, Pluto minus Neptune, before and after the
tick. The direct calculation takes 256 ticks per year. The variational
calculation takes 128, starting at year 150,000.

From the application directory, `python3 -B -m checks.anniversaries`
uses only the Python standard library. It converts the lists back to
the recorded little-endian binary64 values, checks both full file
digests and reconstructs the [two inputs to Lean](../../../reports/survey/agreement/inputs.json).
Each has 4,212 rows of eight values. The last two columns encode the
year and direction of the corresponding entry in the external list
through its cutoff, with zeros elsewhere.

Using the same engine and variables as above, this [short program](event_comparison.py)
runs the compiled Lean check on the reconstructed input and reads
the assumption reports. It requires NumPy and the prepared proof
engine. Use a fresh directory for each cutoff. The following commands
include the extra 320 events in the extended list.

```sh
python3 -B "$t/event_comparison.py" "$engine" "$out/events"
python3 -B "$t/event_comparison.py" "$engine" "$out/events" --audit
```

To use the earlier list add `--year 200000` to both commands and
replace `"$out/events"` with `"$out/earlier"`. Both repeats matched
the original table bytes, Lean source, compiled file and assumption
report. These are checks on the numerical records. They leave the
error in the two simulated paths open.

### How much room is left in the frame test

The peak [recorded inverse norm](../../../reports/geometry.json) was
562,248,171.0588053 at year 963,496.296875. The test on the
[proposed inverse](../../SS9L/Frames.lean) uses $C = 649{,}995{,}000$.
The geometry report's second ratio uses the round number 650,000,000.
The [frame test](SurveyRecord.lean) reserves 5,000 of that for the bound
on the true inverse. With the proposal limit, the peak uses about 86.50%
of $C$, so $C/x - 1$ is about 15.61% at the peak $x$.

| Test on each recorded 25-year maximum $x$ | Number of failures in 34,000 blocks |
|---|---:|
| Proposed inverse cap, $x \le C$ | 0 |
| Allow a 20% increase of $x$, so $6x \le 5C$ | 141 |
| Keep 20% of $C$ unused, so $5x \le 4C$ | 980 |

The first two results follow from [the Lean table check](../../../reports/survey/limits/statement.txt).
The two stricter tests can both be recomputed by Python using exact fractions
of the stored binary64 values. The last row is a separate calculation.
[The lists of affected blocks](../../../reports/survey/thresholds.json)
use indices starting at zero. Index $i$ denotes the interval beginning at
year $150000+25i$. For the published raw block file, use

```sh
python3 -B million/thresholds.py "$p/long/blocks.f64" --check
```

The input hash must match exactly. None of these counts is a count of
failed orbit proofs. A successful sampled test gives no assurance that
the integer trajectory will stay close enough to inherit the margin.

## Stress on the frame and a way to repair an inverse

The [frame test](frames.py) compares a matrix $A$ from the integer archive
with the independently calculated $G$ at the same date, after rounding
both to the same grid. For the 201 shared dates through 200,000 it checks

$$
L(t)=G+t(A-G),\qquad
\|L(t)x\|\leq \|x\|\leq 600000000\,\|L(t)x\|
\qquad (|t|\leq 1000).
$$

This is a test of a particular direction in matrix space. It cannot
control every change of 1,000 times the observed size. [inverse.py](inverse.py)
deduces existence of an encodable inverse accepted by the frame test
for matrices within $10^{-10}$ in the induced norm of one of these
$L(t)$. It does not assert that a particular generator finds that inverse.

The [extended comparison](../../../reports/survey/stress/README.md) goes
through 250,000 with a multiplier of **375**. Extending 1,000 to the
entire range would be false. [Two counterexamples](FrameExample.lean)
refute that estimate and can be verified without the survey files.
Both multipliers exceed 1, the difference between the two recorded
matrices. See the [reproduction commands](../../../reports/survey/stress/README.md#reproduce-the-checks)
for both tests.

[recovery.py](recovery.py) instead starts from the actual Rust suggestions
on the selected survey states. It tests a sufficient condition for
[three rounded Newton updates](Newton.lean). If the target matrix lies
within $2.3\cdot10^{-10}$ of the tested matrix in induced norm, the three
updates give an encodable inverse accepted by the [frame test](Recovery.lean).
A second version assumes the forward bound and a weighted error bound
of 0.13. This is a local recovery guarantee. It cannot bound the frame
difference accumulated between the survey and a later proof attempt.
No extra recovery cost has been included in the cluster estimate.

```sh
args=("$engine" "$p/long" "$out/frames" --inputs "$checkpoints")
python3 -B "$t/frames.py" "${args[@]}" --controls
python3 -B "$t/frames.py" "${args[@]}" --audit --replay
args=("$engine" "$out/frames" "$out/inverse")
python3 -B "$t/inverse.py" "${args[@]}"
python3 -B "$t/inverse.py" "${args[@]}" --audit
args=("$engine" "$p/long-cases" "$out/recovery")
python3 -B "$t/recovery.py" "${args[@]}" --controls
python3 -B "$t/recovery.py" "${args[@]}" --audit
```

### Two different limits on a proposed inverse

The [scan of the proposals](entries.py) reads 74 groups of 9,400 matrices
in total. It checks 27,410,400 entries in 507,600 rows, using their
integer encodings with denominator $2^{96}$. The Rust proposal generator
tests each floating-point inverse entry against $2^{29}$ before rounding.
A separate test constrains the sum of absolute values along each row.
Comparing these two maxima to one limit would give the wrong margin.

| Quantity | Limit | Largest recorded value | Share used | Year and zero-based indices |
|---|---:|---:|---:|---|
| Absolute entry after encoding | 536,870,912 | 340,931,594.3842 | 63.50% | 986,000, row 52, column 48 |
| Absolute row sum | 649,995,000 | 562,248,171.0588 | 86.50% | 963,496.296875, row 51 |

The [results](../../../reports/survey/recovery/entries.json) identify
both sources and the extreme rows. Run the first command below for a
fresh survey scan after `recovery.py`. The second reads only the stored
reports, reconstructs the checkpoints from the two included matrix pairs
and state vectors, and verifies both maxima against the group summaries.
To replay those two proposals with the original trusted executable, add
`--rust "$engine/formal/build/million/propose"`. This option checks
the digest of the surveyed Rust executable before using it.

```sh
python3 -B "$t/entries.py" "$p/long-cases" "$out/recovery" "$out/entries.json"
python3 -B -m checks.inverses
```

## Crossing counts and the change of frame

A numerical sign test sees 4,210 changes of Neptune–Pluto radial order
at annual dates. Two more changes within a single year can disappear
from this count. [census.py](census.py) combines the annual positions and
velocities with the curvature argument in [YearBend](YearBend.lean) and
[YearClass](YearClass.lean). [YearTable](YearTable.lean) specifies what
must hold on the whole interval for the entries to imply a physical count.
[attachment.py](attachment.py) relates these hypotheses to the two parts
of the proposed annual proof and the change of frame at year 150,000.
The [conclusion of 4,212 transverse crossings](../../../reports/census/FullCensus.txt)
remains conditional. The required annual witnesses are part of the missing
million-year proof.

```sh
args=("$engine" "$p/full" "$out/table")
python3 -B "$t/census.py" "${args[@]}" --controls
python3 -B "$t/census.py" "${args[@]}" --audit
args=("$engine" "$out/table" "$out/attached")
python3 -B "$t/attachment.py" "${args[@]}"
python3 -B "$t/attachment.py" "${args[@]}" --audit
```

For the isolated year labelled 575,130, [double.py](double.py) starts
from a [survey checkpoint](../../../million/seeds/independent-575000.txt)
at 575,000, advances the numerical proposal by 130 years and checks
one year in Lean. Both crossings occur within that year. The local
conclusion only concerns the state after the numerical advance.

```sh
args=("$engine" "$checkpoints/independent/t575000.bin" "$out/double")
python3 -B "$t/double.py" "${args[@]}"
python3 -B "$t/double.py" "${args[@]}" --audit --replay
```

A separate two-year experiment tests the exact matching condition at
150,000. Only the [selected inputs](../../../million/seeds/manifest.json)
are needed. [LocalChange](LocalChange.lean) takes one year on each side.
The data at the join have *identical positions and velocities*. Changing
the matrix at the join affects the transported error estimates. This test
does not require or imply a physical proof for the preceding 149,999 years.

```sh
grid="$engine/formal/million/grid.py"
for y in 149999 150000
do
  side=early
  if [ "$y" = 150000 ]; then side=later; fi
  python3 -B "$grid" plan "$out/y$y" --start "$((y*128))" --stop "$(((y+1)*128))" \
      --inputs "$checkpoints/$side" --center "$checkpoints/early/t150000.bin"
  python3 -B "$grid" all "$out/y$y"
done
args=("$engine" "$out/y149999" "$out/y150000" "$out/seam")
python3 -B "$t/seam.py" "${args[@]}"
python3 -B "$t/seam.py" "${args[@]}" --audit
```

## Joining an actual orbit proof to the count

After a [production prefix](../../../million/kit/README.md#a-short-run-on-the-production-grid),
[export_prefix.py](../../../million/export_prefix.py) takes the compact
records from a trusted kit, verifies their hashes and joins, and makes
a starter for the same engine. The export can be passed as `--starter`
to [bundle.py](../../../million/kit/bundle.py) for another production kit.
The [transfer experiment](../../../cost/BLOCKS.md#moving-a-proof-to-a-kit-with-the-same-engine)
checks the proposal digests for every year of the 250-year proof.
Do not install cached results on a run meant to measure a fresh proof.
[prefix_census.py](prefix_census.py) uses the annual physical proofs and
checks the observations against their actual endpoints. For this prefix
only, the hypotheses about the trajectory have been discharged.

Run these commands from the application directory. Set `kit` to the
production kit with its saved prefix, in a different directory from the
sparse pilot. The path below assumes `"$work/production"` was used to
extract `full.tar.gz`.

```sh
kit="$work/production/ss9-million"
N=250
python3 -B million/export_prefix.py "$kit" "$out/starter" --years "$N"
python3 -B million/export_prefix.py "$kit" "$out/starter" --years "$N" --audit
args=("$kit" "$out/starter" "$p/full" "$out/observed" --years "$N")
python3 -B "$t/prefix_census.py" "${args[@]}"
python3 -B "$t/prefix_census.py" "${args[@]}" --audit
```

Use `N=25` for a single completed worker after running `./run prefix 25`.
For an independent regeneration of the compressed proposals add `--replay`
to the export audit. The active CPU budget covers the proof of orbital
bounds. It excludes the separate crossing analysis and the optional tests
in this directory.
