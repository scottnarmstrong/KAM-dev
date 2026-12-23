# How to audit the results

Start with the [claims and initial conditions](../README.md) or go directly to the
[CPU-hour derivation](../ZOHAR.md). The files here are records of runs. A hash binds a
record to the data or object named by the run. It cannot replace a derivation of the
record or a rerun of the arithmetic.

In the parent folder, `python3 -B check.py` checks [SHA256SUMS](../SHA256SUMS), recovers
the nine exact input vectors, checks the time and step counts across reports, compares
checkpoint hashes, reads the theorem and assumption logs, and checks the pilot inputs
to the cost model. `sha256sum --quiet -c SHA256SUMS` also works for the file hashes.
Large numerical tables, generated Lean objects, build caches and executables are excluded
from this index. The engine inventory describes the version used for the timings.
Its paths are relative to the original build.

## Follow one claim through the records

**Ten bodies starting at the epoch.** For the new 25-year pilot, read the
[annual log](../cost/measurements/worker.log.txt), [joined theorem](../cost/measurements/conclusion.txt),
[assumptions](../cost/measurements/assumptions.txt), [artifact hashes](../cost/measurements/record.json)
and [fresh import](../cost/measurements/verified.json). The [rebuilt example](../cost/rebuild/)
checks the same interval on a smaller grid. The [budget note](../ZOHAR.md#repeat-of-the-original-25-years)
explains all three new timings and the identity checks. The [separate crossing result](first-25-crossing.json)
adds one decision for annual observations. The [older 250-year proof](previous-250-theorem.txt)
uses `SS9N.Motion` and a $2\cdot 10^{-26}$ initial box. Its [assumptions](previous-250-assumptions.txt)
contain 250 decisions. Compare its [artifact hashes](previous-250-record.json) with the
[import and replay](previous-250.txt). The replay regenerated 21,553,252,575 bytes of
witnesses. The two versions have different predicates. The older proof cannot discharge
the new 250-year obligation by virtue of the dates alone.

**170,000 years.** The [comparison](external-170000.json) is a [prefix](prefix-170000.json)
of the longer external computation. The last of the [three segments](integration-170000.json)
retains its original target of 200,000 and has no end marker at 170,000. Hence the flags
`complete` and `production` are both false. A byte comparison with the finished run
checked the 800 complete 25-year blocks and 81 checkpoint files from year 150,000 to
170,000, including the endpoints. The [ledger](record-170000.txt) checks 6,800 block
summaries. The [motion theorem](conditional-170000.txt) explicitly requires two collections
of local step conditions and a common interface. [Individual trials](screen-170000.json)
at 681 dates tested one tick every 250 years starting at the epoch. The
[replay](screen-review-170000.json) reports 687 steps, 11 decisions and
`intervals_connected: false`. The [radial check](radial-170000.json) resolves 1,254
transverse exchanges. None of these files is a closed Lean proof of 170,000 years.

**200,000 years.** The [production comparison](external-200000.json) and
[segment record](integration-200000.json) include the actual end marker, the
frame change at 150,000, 8,000 blocks, 25,763,427 accepted steps and 326,854
half steps. The external argument uses integer interval calculations and rational
comparison at radius $10^{-27}$ in its scaled coordinates. The successful method is
`mean`. A more conservative uniform comparison failed. Read the
[conditional Lean theorem](conditional-200000.txt) to see precisely what step-level
hypotheses are still needed. The [separate radial check](radial-200000.json) resolves
all intervals and proves 1,462 transverse exchanges. The earlier summary conservatively
says `radial_count_exact: false` because it used only the annual signs. A
[refined minimization](closest-200000.json) isolates the closest Neptune–Pluto approach
in this interval near year 177,382.07044 at 17.3111317373 AU.

## The million-year feasibility tests

Start with the [numerical methods and short reproduction commands](../million/README.md).
The [source and timing records](numerical/) include the build inputs, tests,
checksums of the first 250 years in each run, the [axis calculation](numerical/survey-energy.json)
and a [comparison to external interval data](numerical/survey-overlap.json). Each
binary prefix used in the short test was compared against the saved long run.

* [Direct trajectory](direct.json) and [observations](observations.json). Starting at
  the epoch, 256 numerical steps per year gave 256,000,001 sampled points. The closest
  sampled pair was Venus and Earth–Moon at about 0.23172224 AU. The narrowest distance
  margin, about 0.010255 AU, occurred for Sun–Venus. The largest observed relative
  semimajor-axis departure from the reference was about 1.3544%.
* [Table check](direct-table-lean.json). Forty compiled decisions checked 40,000 rows
  of recorded 25-year extrema. The theorem concerns the encoded numbers and tests.
  A floating-point solver may have missed an extremum or departed from the exact orbit.
* [Angles](angles.json) and [overlap](overlap.json). Annual observations give 4,210
  exchanges of radial order. The finer grid gives 4,212. The [local theorem](local-pair-theorem.txt)
  tests the two exchanges inside the year labelled 575,130 from an independent starting
  state. The overlap compares 801 saved checkpoints with the direct numerical run.
* [Variational run](variations.json) and [geometry](geometry.json). Starting from the
  new frame at year 150,000, 128 numerical steps per year covered the remaining 850,000
  years. The [matrix diagnostics](variation-checks.json) compare two ways to compute
  the inverse on 9,400 samples. The numerical inverse norm used about 86.5% of the cap.
  Any screening requirement of 20% spare capacity would fail.
* [Cross-comparison](comparison.json). At 170,001 shared dates the largest coordinate
  difference between the two numerical runs was about $1.46\cdot 10^{-6}$ AU. The
  3,084 detected changes of Neptune–Pluto radial order in the common interval agree
  in number and direction. Agreement between computations measures consistency. Only
  the continuous proof can bound the error from the exact orbit at every time.

## Late tests and the crossing count

[One year starting at 963,496](local-963496/) contains the largest inverse-frame
norm seen in the survey. A [second test](local-999999/) ends at one million years.
For each, start at a separately generated state, recover the local input from a
250-year grid point, run a year of the physical checker, and join the statement
to its own initial data. Each directory gives the plan, the leaf hashes, the theorem
statement and assumptions, both import reports and the timer. The 214.03 and 178.38
CPU-seconds include recovery from 963,250 and 999,750 respectively. Per-year costs
inside the [first](local-963496/leaf.json) and [second](local-999999/leaf.json)
tests omit recovery. Use the [late test commands](../formal/README.md#reproduce-the-three-timings)
to repeat them. They cannot be concatenated with the proof from the epoch.

There are 4,210 changes of sign in the sampled annual Neptune–Pluto radial ordering
and two additional crossings within the year beginning at 575,130. Forty compiled
checks cover [the table](census/RadialTable.json) of 1,000,001 annual samples.
[The resulting implication](census/FullCensus.txt) states exactly what an orbit
proof would have to provide for the [physical count](census/FullCensus.json).
Its [assumptions](census/FullCensus-axioms.txt) include those table decisions.
The theorem still takes the two paths observing the table and the frame change as
arguments. These 40 decisions are separate from the million dynamical decisions
in the CPU estimate.

## Exoplanets

For Kepler-47, the [base theorem](kepler47/K47Certified.txt) uses the same
500 leaves as the [five-shell corollary](kepler47-theorem.txt). The
[artifact record](kepler47/record.json) identifies the theorem object imported
in the [corollary record](kepler47-lean.json). Its [timer](kepler47/elapsed.time)
omits the original command line containing local paths. The
[occurrence of each native decision](kepler47/K47Certified-axioms.txt) is checked
by name against the expected 512-step slices.

For Kepler-47, [the input](../exoplanets/kepler47/table7.txt) and
[external comparison](kepler47-250.json) have the same data hash. The external initial
radius $10^{-23}$ uses a quarter AU for length and 1461/1024 days for time. Its tighter
shells, osculating elements and all 250 years of crossing counts are separate from
the [Lean shell theorem](kepler47-theorem.txt). The latter uses a $10^{-24}$ box
and a Julian year as its final unit of time. Check [the 500 decisions](kepler47-axioms.txt)
against the [import and object hashes](kepler47-lean.json). The [timing](kepler47-timing.json)
covers the earlier assembly of the 256,000-step chain. The shell conversion and final
import have their own small timings. The [first-year count](kepler47-crossings-K47Survey.txt)
has its own [record](kepler47-crossings-record.json) and [assumptions](kepler47-crossings-K47Survey-axioms.txt).

For HR 8799 the [dyadic centre](../exoplanets/hr8799/twist/focus/center.json) gives
the first 16 coordinates divided by $2^{320}$. Append eight zeros for the vertical
coordinates. The [rational comparisons](../exoplanets/hr8799/stability/basic.json)
record five choices of radius and time. The argument controls the motion up to an
adjustment of time and common rotation. It is an external proof for a constructed
state near a fit. The cost estimate for the Solar System uses no exoplanet timings.
