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

**Ten bodies starting at the epoch.** For the original 25-year timing pilot, read the
[annual log](../cost/measurements/worker.log.txt), [joined theorem](../cost/measurements/conclusion.txt),
[assumptions](../cost/measurements/assumptions.txt), [artifact hashes](../cost/measurements/record.json)
and [fresh import](../cost/measurements/verified.json). The [first rebuild](../cost/rebuild/) and
[clean build](../cost/clean/) check the same interval on a smaller grid.
The [budget note](../ZOHAR.md#repeat-of-the-original-25-years) explains
the timings and the identity checks. The [separate crossing result](first-25-crossing.json)
adds one decision for annual observations. The [older 250-year proof](previous-250-theorem.txt)
uses `SS9N.Motion` and a $2\cdot 10^{-26}$ initial box. Its [assumptions](previous-250-assumptions.txt)
contain 250 decisions. Compare its [artifact hashes](previous-250-record.json) with the
[import and replay](previous-250.txt). The replay regenerated 21,553,252,575 bytes of
witnesses. The two versions have different predicates. The older proof cannot discharge
the new 250-year obligation by virtue of the dates alone.

**275 years from the epoch.** The new checker first established the
[initial 250 years](../cost/early/statement.txt) in 32,351 accepted
steps with 250 annual decisions. See [the record of all ten workers](../cost/early/annual.json)
and the [import](../cost/early/verified.json). Moving these results to
a different kit with the same engine [reproduced the proposals](transfer/replay.txt)
and [the proof](transfer/import.txt).

The [next 25 annual records](boundary/annual.json) start from the
saved file at year 250 and agree with the first ten workers at the
common endpoint. The [first two levels of joins](boundary/joins.json)
and [composition](boundary/composition.json) gave a single
[275-year statement](boundary/statement.txt) from the epoch.
Both [fresh imports](boundary/imports.json) give **35,590 accepted
steps**, 275 decisions and matching proof and assumption digests.
[The proof for nearby initial states](boundary/assumptions.txt)
uses exactly the same decisions as the proof at the epoch.
The [timing study](../cost/BLOCKS.md) gives the measurement and
reproduction commands. A separate [test of the checker](probes/README.md)
exercises two versions of valid input and nine changes for each tick.

**250 years at the other end.** The [local proof](../cost/late/statement.txt)
starts at the numerical state labelled year 999,750.
It covers 250 years with 32,307 steps. See its [annual records](../cost/late/annual.json)
and [assumptions](../cost/late/assumptions.txt). A proof starting
from a different point in phase space cannot be appended to the
initial 275 years merely by changing the advertised dates.

A [production task at the other end of the input archive](edge/README.md)
uses the maximum replay offset, 225 years. Lean also checked
[26 local years](edge/statement.txt) across the boundary at 250,000.
Only the [first 25](edge/worker.time) are part of the task timer.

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

**First 250 years with the external solver.** The
[short commands](../continuation/README.md#check-the-first-saved-interval)
reproduce the [comparison with the long run](external/first250/comparison.json).
Both endpoint hashes, all 251 annual rows and all 40 lines of the ten
production blocks agree. The log header and end marker specify different
run lengths. The [short comparison](external/first250/summary.json)
accepted 32,351 steps, including 702 half steps. The
[radial check](external/first250/radial.json) also gives two exchanges.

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

**250,000 years.** The [four segments](integration-250000.json)
passed the external comparison at radius $10^{-27}$ in scaled
variables. This includes the preceding 200,000 years. The
[summary](external-250000.json) records 32,163,699 accepted steps,
including 327,398 half steps. The [radial check](radial-250000.json)
counts 1,782 transverse exchanges and leaves no unresolved intervals.
The [new minimum](external/minimum/README.md) for Neptune and Pluto is
about 17.25942213 AU at year 237,190.67604. Its location is specific
to this model. See [the longer comparison](overlap-250000.json)
against the direct numerical trajectory and the
[reproduction guide](external/README.md), including the exact rationals,
a recalculation from the archived data and
[conditional estimates](external/README.md#conditional-estimates-beyond-the-last-date)
for longer integrations. The [transfer instructions](external/TRANSFER.md)
use all 1,002 input files, including both frames at year 150,000.

### Repeating the Lean summary check

The [integer logs and reproduction instructions](ledger/README.md)
supply all data needed for this part. Lean checks the summaries
through [170,000](ledger/Joint170Import.txt), [200,000](ledger/Joint200Import.txt)
and [250,000 years](ledger/Joint250Import.txt) by kernel reduction.
For example, `SS9.Log.Joint170.complete` has no assumptions. Read
the type of `SS9.Log.Joint170.epoch` below it in the same file. It
requires left and right collections of local tests and the matching
interface. Discharging the counts alone cannot remove those arguments.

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

### Ten thousand independent short proofs

For the [4,001 regular dates and 5,999 extra cases](../formal/million/pilots/README.md#ten-thousand-independent-short-proofs)
we have [two closed Lean results](trials/summary.json). The regular
dates are 250 years apart. Each case proves the real motion bounds for
1/128 year from its own box of initial values. In 239 of the cases the
test used two half steps. The other 9,761 used a full step. An
[independent pass](trials/replay.json) regenerated the proposals,
checked the recorded identities and imported the results again.

For a separate check with the second frame, we used
[201 integer checkpoints](survey/grid/summary.json) at 250-year
intervals from 150,000 through 200,000. These come from the external
solver. They cover dates already represented in the regular test.
They passed with one step per case, including a [replay](survey/grid/replay.json).

#### Which tests came closest to their limits

We checked the entry conditions on all 10,000 starts, then repeated
16 detailed tests on [420 selected inputs](trials/diagnostic-selection.json).
They include the split cases, dates with large matrix norms and selected
extrema. There are [659 step records](trials/diagnostic-measurements.json).
For each ratio, [Margins.lean](../formal/million/pilots/Margins.lean)
rounds up to the next part per billion. Larger ratios indicate less room.
Here are some of the [largest recorded ratios](trials/diagnostic-summary.json).
The dates are numerical labels on the test inputs.

| Test | Largest fraction of allowance, approximate | Year |
|---|---:|---:|
| Lower bound on squared distance | 0.970826 | 959,101.26 |
| Upper bound on squared distance | 0.965728 | 958,614.95 |
| Frame row sum at entry | 0.907446 | 149,750 |
| Inverse row sum at entry | 0.865004 | 963,496.30 |
| Acceleration residual | 0.015297 | 824,930.74 |

The [second sample](survey/grid/diagnostic-summary.json) uses 19 of the
201 archived states. These diagnostic ratios measure terms in the
arithmetic checks. They do not measure error in the actual solution or
give a probability of success for an untested step.

### Two integrations at the same dates

The [coordinate comparison](survey/agreement/states-statement.txt) has
69 compiled decisions for 170,001 shared dates from 150,000 through
1,000,000 at five-year intervals. It proves absolute component differences
of at most $1.455149\cdot10^{-6}$ AU for positions and
$4.7334518\cdot10^{-5}$ AU per Julian year for velocities. The
[definition](../formal/million/pilots/Agreement.lean) multiplies the
stored velocity by 32 to express it in these units.

One more [compiled test](survey/agreement/events-statement.txt)
checks the brackets and directions. For all 3,084 recorded exchanges
in the overlap, the direct run's interval of length 1/256 year lies
in the second run's interval of length 1/128 year. The first 1,462
recorded exchanges fall in the years and directions indicated in
[the external list through year 200,000](radial-200000-full.json).
The [result](survey/agreement/summary.json) identifies the precise
inputs and the two fresh imports. Each comparison concerns the
recorded values. An error shared by both integrations could pass.

The [extended check](survey/agreement/extended/events-statement.txt)
uses the [later external list](radial-250000-full.json). It confirms
the year and direction of all 1,782 recorded changes through 250,000
and the 3,084 nested pairs over the full numerical overlap. The
[summary](survey/agreement/extended/summary.json) retains the same
state comparisons. To repeat either event proof without generating
the full trajectory, use the [short instructions](../formal/million/pilots/README.md#recheck-the-event-lists-without-repeating-a-simulation).
The [input digests](survey/agreement/inputs.json) refer to the exact
bytes read by Lean. No part of this comparison enters the proof-worker
timing.

### How much the frame tests establish

* The [survey result](survey/limits/statement.txt) uses 34 compiled
  decisions for 34,000 blocks of 25 years. The maximum measured
  inverse norm rounds up to 562,248,172. [Increasing all the recorded
  maxima by one fifth](../formal/million/pilots/README.md#how-much-room-is-left-in-the-frame-test)
  would violate the proposal limit of 649,995,000 in 141 blocks.
  Requiring one fifth of the limit to remain unused would reject 980.
  These are two different hypothetical changes.
* For 201 pairs of matrices from the common interval ending at year
  200,000, [SharedFrames](survey/frames/statement.txt) proves operator
  bounds on the line through each pair, up to 1,000 times the observed
  difference in either direction. [SuitableInverse](survey/inverse/statement.txt)
  proves existence of a usable encoded inverse within an additional
  $10^{-10}$ in induced norm. Both results use the same seven compiled
  decisions. The [general existence lemmas](survey/inverse/generic.txt)
  use only `propext`, `Classical.choice` and `Quot.sound`.
* On the [extended set of 401 pairs](survey/stress/README.md) through
  year 250,000, the same estimates hold up to 375 times the observed
  difference. Two [Lean counterexamples](survey/stress/negative/statement.txt)
  rule out using 1,000 over this longer interval. The test only varies
  a single direction at each date.
* In a separate [test using actual Rust proposals](survey/recovery/statement.txt),
  74 decisions checked 9,400 surveyed matrices from year 150,000 onward.
  Three rounded Newton iterations starting from the proposed inverse
  suffice for a target matrix within $2.3\cdot10^{-10}$ in induced norm.
  The alternative weighted condition is in the [test guide](../formal/million/pilots/README.md#stress-on-the-frame-and-a-way-to-repair-an-inverse).
  This does not control how far the production frame will drift from
  those samples. A failed annual check still needs a successful retry.
  The [entry scan](survey/recovery/entries.json) distinguishes the
  absolute size of one entry from the sum for a whole row. Their
  maxima used 63.50% and 86.50% of their respective limits. See
  [how to reproduce the measurements](../formal/million/pilots/README.md#two-different-limits-on-a-proposed-inverse).

### Testing difficult dates for a whole year

The [following tests](../formal/million/pilots/README.md#repeating-the-checks-near-the-tested-limits)
start at the beginning of a year chosen using the diagnostics above.
In each case the independent proposal generator advances from a saved
checkpoint. That part of the calculation supplies an initial state.
The theorem covers the next year for that state and its $10^{-32}$ box.
No link to the original epoch is asserted.

| Independent year label | Selection criterion | Steps | CPU-seconds for the worker including replay |
|---:|---|---:|---:|
| [149,750](local-149750/record.json) | Forward frame | 128 | [44.49](local-149750/timing.time) |
| [874,433](local-874433/record.json) | Pluto semimajor axis | 130 | [140.03](local-874433/timing.time) |
| [958,614](local-958614/record.json) | Upper squared distance | 128 | [100.62](local-958614/timing.time) |
| [959,101](local-959101/record.json) | Lower squared distance | 130 | [95.99](local-959101/timing.time) |

The [two-year transfer test](survey/seam/statement.txt) uses one
annual proof on each side of the change of frame at year 150,000.
It checks agreement of the physical state when the frame changes.
[Both fresh imports](survey/seam/imports.json) depend on two compiled
decisions. There is still a gap from the original epoch to this
local starting point.

### What one million compiled decisions tell us

There are 1,000,001 anniversary samples from the direct numerical run.
One compiled Lean test covers the first two samples. Each remaining test
covers one more sample. In total there are 1,000,000 decisions in 400
modules, each responsible for 2,500 new years. The [annual theorem](survey/annual/statement.txt)
proves [the specified tests](../formal/million/pilots/Anniversaries.lean)
on the exact dyadic values of this table and 4,210 changes of radial
order at these dates. The [summary](survey/annual/summary.json) identifies
the raw annual data, leaf and final object hashes, and the final import.

There is **no time-interval enclosure** in these million decisions.
They test table entries and exercise the handling of a large list of
assumptions. They help measure the cost of the final import. Their
generation cost says little about the cost of proving the differential
equations between the entries. It does not enter the 9,967-hour estimate.

The [historical run](survey/annual/original-summary.json) took
9,095.15 process CPU-seconds including generation and checking.
The [timings](survey/annual/timing.json) distinguish that enclosing
process from each inner operation. A separate import took 27.20
CPU-seconds inside the second audit. The original source generator
removed Lean's heartbeat limit. We regenerated its first group with
the published driver at default limits. The compiled object and the
assumption report were byte-identical. We also verified the input
words and source of all 400 groups against the current generator,
allowing for that one missing option line in the new source.

We then reused those 400 checked objects to rebuild the final assembly
with default limits. This took 77.43 CPU-seconds for the join and 31.54
for another import. The whole reassembly including input checks used
133.49 CPU-seconds, with a reported peak of 1,917,660 KiB.

We also ran [the complete commands](../formal/million/pilots/README.md#what-the-two-numerical-files-can-establish-in-lean)
on the same numerical table with no prior groups. This
[fresh run](survey/annual/default.json) compiled
[all 400 groups](survey/annual/default-leaves.json) and the assembly
at the default limits. Its enclosing CPU time was **5,617.99 seconds**.
Of this, the final assembly took 43.26 seconds and its first import
took 18.03 seconds. The separate audit and second import took
another 25.68 seconds including startup and input checks. Peak
resident memory for the generation command was 1,433,336 KiB.
All 401 Lean object digests and all 401 assumption logs matched the
original run. The two input lists also agree in every group. The
source digests of the group files change when the old option is removed.

The [4,212 numerical tick events](survey/annual/ticks.jsonl) let you
reconstruct the source files without the whole trajectory. Each row
holds the end tick and the two signed differences of squared radii
on either side, with 256 ticks per year. The only year with more than
one event begins at 575,130. Both events leave the annual test blind
to the intervening order. Their right ticks in that year are 100 and
256. The second belongs to the interval ending on the anniversary.
Those two events explain the count of 4,210 in the annual test.

Run `python3 -B formal/million/pilots/yearly_sources.py` from
`applications/planetary-stability` to [convert the event list](../checks/anniversaries.py)
back to the exact binary64 file, check its hash and group the events by
year. This [source check](../formal/million/pilots/yearly_sources.py)
uses only the parity of the counts to reconstruct the Lean source for
each group and compares the 400 digests and final assembly. It neither
reconstructs the coordinates nor runs Lean.

Each of `Yearly.verified` and `Yearly.energy` has the three standard
assumptions and exactly one million named compiler decisions. The two
statements share those decisions. To avoid distributing the 222,000,156
bytes printed by `#print axioms`, we include the [group index](survey/annual/leaves.json)
and an [independent reconstruction](../formal/million/pilots/yearly_assumptions.py)
of the expected bytes. Run
`python3 -B formal/million/pilots/yearly_assumptions.py` from
`applications/planetary-stability`. It checks the digest of each group
log and both final statements' combined output. The eventual physical
proof would also have to process the annual path witnesses and verify
all boundaries.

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

We also regenerated all 40 decisions using the published drivers
at default Lean limits. Compare [the new table summary](census/RadialTable-rerun.json)
with [the earlier one](census/RadialTable.json) and
[the new path implication](census/FullCensus-rerun.json) with
[the original](census/FullCensus.json). Every compiled proof hash and
assumption report agrees. The generated table source has an extra
blank line. The [artifact record](census/RadialTable-rerun-artifacts.json)
includes that source hash. The extra computation establishes
reproducibility of the conditional statement.

The [new calculation](survey/double/statement.txt) reproduced the
[independent one-year statement](local-pair-theorem.txt) byte for byte.
[Four compiled tests](survey/double/checks.json) cover 128 ticks and
[the two imports](survey/double/imports.json) verify the assumption list.
There is one transverse exchange between ticks 49 and 50 and one
between 127 and 128 of the year labelled 575,130. Thus comparing only
the two anniversaries would miss both. The theorem covers the specified
local state and its box. A proof that the orbit from the 1969 epoch
passes through this box remains open.

For a closed physical statement, see the
[proof from the first 250 years](survey/prefix/statement.txt).
The compiled annual orbit tests and the observations both have to
pass. Its [assumptions](survey/prefix/assumptions.txt) include 250
annual decisions and 10 batches of observations. The two crossings
are conclusions from this proof. The remaining 999,750 years in the
physical census still require their own proofs.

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

The [new 250-year survey](kepler47-250-crossings/statement.txt)
proves the same four positive-ray counts as the external calculation.
It checks all 256,000 steps using a [new partition](kepler47-250-crossings/plan.json)
into 250 years. The [268 records](kepler47-250-crossings/modules.json)
identify the annual proofs and each join. The [import results](kepler47-250-crossings/imports.txt)
and [assumptions](kepler47-250-crossings/assumptions.txt) identify the
compiled decisions for `K47Survey.nearby`, `K47Survey.epoch` and
`K47Survey.separated`. This run took 4.48 CPU-hours for the first
pass. It is independent of the Solar System cost model.

We compared this proof with the [536 records from the shell proof](kepler47/modules.json).
The shell proof uses 500 half-year intervals and the new proof uses
250 one-year intervals. The two plans use identical saved inputs.
All **251 common boundaries** have matching endpoint digests, including
the initial point and final endpoint. The [first year on its own](kepler47/first-year-leaf.json)
also has the same proposal, source, compiled proof and assumption log
as the first annual decision in the new run. These comparisons concern
the same initial data and methods. They do not give independent
astronomical observations.

For HR 8799 the [dyadic centre](../exoplanets/hr8799/twist/focus/center.json) gives
the first 16 coordinates divided by $2^{320}$. Append eight zeros for the vertical
coordinates. The [rational comparisons](../exoplanets/hr8799/stability/basic.json)
record five choices of radius and time. The argument controls the motion up to an
adjustment of time and common rotation. It is an external proof for a constructed
state near a fit. [The reproduction guide](../exoplanets/hr8799/README.md)
and [mathematical note](../notes/confinement.pdf) give the model,
the interval estimates and the final exact comparisons. The cost
estimate for the Solar System uses no exoplanet timings.
