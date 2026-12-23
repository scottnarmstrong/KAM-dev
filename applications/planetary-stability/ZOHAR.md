# Why we estimate 10,000 CPU-hours for one million years

**Allocation note for Zohar and anyone reproducing the estimate.** At the original
pilot rates, one forward million Julian years of the spatial ten-body Newtonian
model [SS9-1969](README.md#the-ten-body-claim) comes to **9,967 active CPU-hours**.
That is the basis for the rounded **10,000**. With 25% contingency the estimate becomes **12,459**.

The original proof timer covered a **completed 25-year Lean task**.
C++ and Rust generate candidate data. Lean's `native_decide` executes
integer tests compiled from Lean. The timings include both parts. A separate numerical
test reached one million years. The full million-year Lean certificate is still open. These
numbers estimate the work to produce it, conditional on successful checks at roughly the
observed cost. There is no claim of a bound on runtime or a guarantee of success.

**For a cluster request**, treat 10,000 as an optimistic estimate of
active work. The original measurements leave only **32.8 CPU-hours**
below that limit. The [same pilot run twice more](#repeat-of-the-original-25-years)
projects to **13,341 and 13,489 CPU-hours** before contingency. For
billed time including waits, use the [reservation estimates](#planning-an-allocation).

The model includes the Sun and nine bodies from Mercury through Pluto,
with Earth and the Moon represented by their barycentre. The proof
would bound distances and osculating semimajor axes at every real date.
The [short reproduction guide](cost/README.md) needs only the Python
standard library for the cost calculation.

## Four numbers to add

| Work | Count | Pilot CPU-seconds per unit | CPU-hours |
|---|---:|---:|---:|
| Make witnesses and prove 25 years at a time | 40,000 tasks | 841.77 | 9,353.000 |
| Recover each task's starting state and frame | 4,500,000 replay years | 0.41052 | 513.150 |
| Combine annual proofs within stages | 66,700 joins | 0.53 | 9.820 |
| Advance the saved checkpoints from 200,000 to 1,000,000 | 800,000 years | 0.41052 | 91.227 |
| **Sum before rounding individual rows** | | | **9,967.196** |

Read [the 25-year worker](cost/measurements/worker.time),
[the 250-year generator](cost/measurements/prepare.time) and
[the 16-way join](cost/measurements/join.time). Add user and system
CPU time in each file. The generator gives 102.63 / 250 = 0.41052
CPU-seconds per simulated year. With [these counts](#how-the-four-terms-are-measured),
the whole calculation by hand is

```text
[(40,000 × 841.77) + ((4,500,000 + 800,000) × 102.63 / 250)
                   + (66,700 × 0.53)] / 3,600
= 35,881,907 CPU-seconds / 3,600
= 9,967.196388… CPU-hours.
```

Run `python3 -B cost/estimate.py --json` in this folder for the four
terms in `projection.cpu_by_component` and the unrounded total in
`projection.cpu_hours`. The files above are sufficient for the three rates.
The script also checks the dates, counts and identities of the pilot.

### Check the arithmetic independently

The [machine-readable calculation](cost/calendar/basis.json) includes
the paths and SHA-256 digests of the nine timers for all three pilots.
Each run has its own total. Use `measurements` for the original
estimate. Every field ending in `_cs` uses **centiseconds**.
The [independent script](cost/basis.py) imports only the Python
standard library. It enumerates the starts in the
[calendar](cost/calendar/calendar.jsonl), computes their offsets from
the preceding saved dates, reconstructs all four levels of joins and
reads the user and system times separately. From this directory run

```sh
python3 -B cost/basis.py | cmp - cost/calendar/basis.json
```

An exact match produces no output. Divide `measurements.total_cs`
by 360,000 to convert to hours. The fields `rebuild` and `clean`
give independent prices for the same work under different loads.
This checks the accounting. The [full record checks](check.py) also
compare the pilots, statements and assumptions.

### Check the arithmetic in Lean

[Allocation.lean](cost/Allocation.lean) needs only Lean 4.35.0.
With this toolchain already installed, run the following from the
application directory or the root of the small ZIP.

```sh
elan run leanprover/lean4:v4.35.0 lean cost/Allocation.lean
```

Keep the `.time` files next to the source as distributed. Nine
`#guard` commands read the original and repeat timers during elaboration.
They check the command, successful exit and user plus system charge for
each task. These are executable file checks, separate from the six
arithmetic theorems. As controls, changing one centisecond in each
timer, the task name or an exit status in temporary copies caused the
corresponding guards to fail.

The [six printed results](cost/calendar/arithmetic.txt) each say
`does not depend on any axioms`. The file imports only `Init` and
uses no `native_decide`. The theorem `counts` checks the calendar
arithmetic. The identity `accounting` holds for any choice of rates.
`reference` checks the total **3,588,190,700 centiseconds**, the
nearest thousandth of a CPU-hour and the rounded cost with contingency.
`repetitions` checks both slower totals. `updated` proves that the new
inventory saves exactly 200 generator calls. `cap` proves both worker
thresholds below for every whole-centisecond worker time.

The clock readings are **inputs** to these theorems. The
[Python check](cost/basis.py) matches all 18 user and system entries
in the Lean source to the nine raw timing files and records the
source hash. [A control](cost/test_estimate.py) moves one centisecond
from system to user time in each timer in turn. All nine mismatches
are detected even though the totals do not change. Lean does not
measure a run or certify a future cost.
These statements have no orbital hypotheses or conclusions.

### Would a strict limit of 10,000 active CPU-hours suffice?

There is very little headroom at the reference rates. If $G$ is
the time in CPU-seconds for 250 generator years, $J$ the time for
one join and $f$ a multiplier for the contingency, the average
25-year worker **with zero replay** must take at most

$$
\frac{36{,}000{,}000 / f - 21{,}200 G - 66{,}700 J}{40{,}000}
\quad \text{CPU-seconds}.
$$

With $G = 102.63$ and $J = 0.53$, the largest times to the centisecond
are **844.72 seconds** without contingency and **664.72 seconds** if
the same limit must also cover a 25% contingency. The original 841.77
fits the first threshold by only 2.95 seconds. Both repeats exceeded
it. This calculation concerns active CPU time. A hard limit on billed
core-hours also has to cover the reservation schedule below.

## Planning an allocation

Two [repeats under load](#repeat-of-the-original-25-years) gave identical
pilot proofs and slower timings. Their rates project to **13,341** and
**13,489 active CPU-hours**, or **16,676** and **16,861** with the same
contingency. For the tests using all ten worker offsets at the beginning
and end of the run see [the 250-year comparisons](cost/BLOCKS.md).

**For a cluster request**, first time the [pilot](formal/README.md#reproduce-the-three-timings)
on a target node at the intended concurrency. A short [checker test](reports/probes/README.md)
is available before timing. It exercises four accepted and 18 rejected inputs. With 128 proof workers, a separate
generator, staggering and 25% contingency, the following are different scenarios
for one calculation. Choose the row that matches the node. Do not add the rows.

| Conditions | Estimated allocated core-hours | Rounded request |
|---|---:|---:|
| Original elapsed rates, staggered | 14,027 | 15,000 |
| Original elapsed rates, all workers reserved immediately | 16,241 | 17,000 |
| First repeat CPU rates, dedicated busy cores, staggered | 17,935 | 18,000 |
| Clean rebuild CPU rates, dedicated busy cores, staggered | 18,063 | 19,000 |
| First repeat elapsed rates, shared processors, staggered | 22,278 | 23,000 |
| Clean rebuild elapsed rates, shared processors, staggered | 23,709 | 24,000 |

If the machine is unknown, make the first 50,000 years a decision point.
The [reservation model](#from-cpu-hours-to-a-reservation) explains why the
total charge can exceed the sum of active CPU times.

## Reproduce the estimate on a laptop

For a small download, the [Git commands](cost/README.md#download-just-the-estimate)
fetch only the budget files into the working directory. To extract
those files from an existing clone, use the ZIP command below.
The [export command](#export-only-the-budget-calculation) includes the
timers, the calculators, the short Lean file, the pilot records and 14 tests.

For the 10,000 figure alone, run **`python3 -B cost/estimate.py`** from
`applications/planetary-stability`. It uses only Python 3.10+ and the
standard library. Look for **9,967.196 CPU-hours**. To get the same
four terms in JSON, add `--json`. The [hand calculation](#four-numbers-to-add) uses the
same 200,000-year starting inventory.

The commands below check the arithmetic and the other timing scenarios
without network access.

```sh
python3 -B check.py
python3 -B cost/test_estimate.py
python3 -B cost/calibrate.py reference --workers 128 --margin 25
python3 -B cost/calibrate.py read cost/rebuild --workers 128 --margin 25
python3 -B cost/calibrate.py read cost/clean --workers 128 --margin 25
python3 -B cost/test_calibrate.py
python3 -B cost/blocks.py
python3 -B cost/test_blocks.py
python3 -B cost/joins.py
python3 -B cost/test_joins.py
python3 -B cost/boundary.py
python3 -B cost/test_boundary.py
python3 -B cost/replay.py
python3 -B cost/test_replay.py
python3 -B cost/generator.py
python3 -B cost/test_generator.py
python3 -B cost/test_zohar.py
python3 -B cost/estimate.py --workers 128 --margin 25 --json
python3 -B cost/estimate.py --ready 0
python3 -B cost/estimate.py --compact-pilot --workers 128 --margin 25
```

The [calculator](cost/estimate.py) reads three GNU time logs and the proof records. It
checks coverage, engine identity, checkpoint digests, the original and compressed proof
identities, and the reported assumptions of both final pilot theorems. The
[tests](cost/test_estimate.py) repeat the arithmetic in rational centiseconds, vary worker
counts and exercise the cases with and without saved inputs. These are inexpensive record
checks. They do not execute the original proof. The
[interactive calculator](million/view/million.html) also runs offline after download.
Its [guide](million/view/README.md) walks through the original 14,027 core-hour
estimate and explains how to change the timings.

Run [test_zohar.py](cost/test_zohar.py) to compare the displayed tables
with the underlying records. For automatic reuse, read `cpu_by_component`
and `cpu_hours` under `projection` in the output of
`python3 -B cost/estimate.py --json`. Those are the four contributions
and total at zero contingency. Passing `--margin 25` scales all of them
by 1.25. Adding another reserve to that output would apply it twice.

To repeat the experiment, follow the [build and measurement instructions](formal/README.md#reproduce-the-three-timings).
The [calibration tool](cost/calibrate.py) runs the proof on the target node and
substitutes its own three measurements. For the historical schedule see
[the actual 20 stages](cost/calendar/calendar.jsonl) and the [calendar check](cost/calendar/conditional.json).
Run `python3 -B check.py` to compare each stage with the calculator. Its
106,700 scheduled tasks consist of 40,000 proof tasks and 66,700 joins. The 4.5 million
replayed years are measured in years of C++ computation, without a second Lean check.

## How the four terms are measured

### 1. The proof worker accounts for about 94% of the total

The [worker timer](cost/measurements/worker.time) covers `./run work 0 0 0` on a fresh
uncompressed task. Its 821.53 seconds of user CPU plus 20.24 seconds of system CPU give
**841.77 seconds**. Elapsed time was 14 min 39.18 s. Use process CPU including children,
without adding the individual times in the [worker log](cost/measurements/worker.log.txt)
again. The timer includes C++/Rust witness generation for the 25 years, the Lean compiler
and native checks, and worker bookkeeping. The shared library was already built. The
separate final proof import and the repeat of an already saved task are outside this timer.

There are 128 ticks per Julian year. The first 3,200 ticks took 3,230 accepted steps, since
30 ticks used two half steps each. The 25 annual decisions were joined into theorems
[`LongCertified.epoch` and `LongCertified.nearby`](cost/measurements/conclusion.txt).
They start at the actual epoch and include the distance and semimajor-axis conclusions.
The [assumption log](cost/measurements/assumptions.txt) has one compiled decision per
year in each statement. A [fresh import](cost/measurements/verified.json) and a
[compressed run](cost/measurements/compressed.json) agree on the theorem object hash.

To audit the unit of work, open [the stage plan](cost/measurements/stage00.json),
[the 25 annual records](cost/measurements/annual.json) and [the first join](cost/measurements/join.json).
Each year records a witness digest, accepted steps, resource readings, the two
endpoint digests and the Lean files. The 25 witness lengths add to **2,300,542,570 bytes**.
The calculator reconciles each row with the worker log, checks equality of each adjacent
pair of endpoints and reads the first 16 children in order. The kit discards these
large witnesses after verification. A fresh run regenerates them.

The measured rate is **33.6708 CPU-seconds per simulated year**. A million years takes 40,000 such
worker calls. The annual decisions are internal to the workers. Multiplying again by 25,
by the number of bodies, by 45 pairs, or by 128 would count the same work twice.

The pilot used 3,230 accepted steps. The first 10,000 blocks of
the [external calculation](cost/BLOCKS.md#was-the-pilot-unusually-easy)
ranged from 3,200 to 3,243, with a mean of 3,216.3699.
Pricing only that prefix in proportion to its observed step count
would change the result by fewer than ten CPU-hours. A **1%** change
in worker time across all 40,000 jobs would move it by **93.53 hours**.

### 2. Why we pay for 4.5 million extra years of replay

The proof tasks start every 25 years but the saved state and variational frame exist every
250 years. Each worker can regenerate its own start from the preceding saved file, so ten
tasks can proceed independently. Within one interval their start offsets sum to

```text
0 + 25 + 50 + 75 + 100 + 125 + 150 + 175 + 200 + 225 = 1,125 years.
4,000 intervals × 1,125 = 4,500,000 generator-only years.
```

The measured proof task had zero offset. Replaying a prefix advances the generator
without proving its steps a second time. We price replay at the **generator** rate.
This overhead could fall if intermediate starts are saved and shared.

The price per replay year is an approximation. [The emitter](formal/million/paths.py)
uses different schemes before and after year 125,000. The generator timer
at year 150,000 uses the later scheme. As a sensitivity check, the
[external solver](continuation/first.py) with the earlier scheme took
[168.18 CPU-seconds](reports/external/first250/first.time) to repeat the
first 250 years. It produced the same
[annual records and saved endpoints](reports/external/first250/comparison.json)
as the long run. This timer includes input and output checks and ran under
a different load. If we priced the first 500 intervals' replay at that
rate instead, the estimate would rise by
`500 × 1,125 × (168.18 − 102.63) / (250 × 3,600) = 40.969` CPU-hours.
The 250-year worker comparisons below avoid estimating the replay rate
separately.

We also [timed the actual C++ loop](cost/BLOCKS.md#timing-the-replay-loop-inside-the-worker)
at three different offsets, both early and late. Pricing replay at
those rates changes this one term from 513.150 to **657.163 CPU-hours**,
bringing the estimate to **10,111.209 active CPU-hours**. The baseline
keeps the original 0.41052 rate to show how the estimate was made.

### 3. Joins are a small but separate contribution

The plan has twenty stages of 50,000 years. A stage has 2,000 worker tasks and 50,000
annual Lean results. Group consecutive **annual results** in batches of at most 16,
rounding up at each level, to obtain 3,125, then 196, then 13, then 1. That makes 3,335
joins per stage, or 66,700 over all stages. The [first 16-year join](cost/measurements/join.time),
`./run work 0 1 0`, took 0.35 + 0.18 = 0.53 CPU-seconds. This is a proxy for all levels.
Large imports, archive handling and the final combination of the twenty stages need their
own measurements. Even ten times this join rate adds about 88 CPU-hours to the total.

### 4. The serial generator can limit elapsed time

[`./run prepare 150250`](cost/measurements/prepare.time) advanced from the new frame at
year 150,000 through year 150,250. It took 102.10 + 0.53 = **102.63 CPU-seconds**,
or **0.41052 per year**. The [advance record](cost/measurements/advance.json) reports
32,079 steps including 158 half steps. Its start and end hashes match the independently
saved [checkpoints](cost/measurements/environment.json). A comparison of floating-point
diagnostic logs [first showed](cost/measurements/resume.txt) small differences from fused multiply-add settings. The
state and frame files agreed byte for byte. Those auxiliary floating-point norms are
not proof inputs for the Lean interval tests.

The [three additional generator trials](cost/BLOCKS.md#timing-the-serial-generator-at-three-more-dates)
include 747 simulated years ending at years 250,000, 963,497 and
1,000,000. They took 317.10 CPU-seconds. Substituting 317.10 / 747
only for the last term changes **91.227** to **94.333 CPU-hours**
and gives **9,970.303** overall. The two late trials use independent
starts. They time the program without assuming that production can
reach those dates.

The [200,000-year run](reports/external-200000.json) supplies the baseline pool of
checkpoints. Its existence saves only the first 200,000 years of serial generation.
**The estimate prices a fresh proof of every year.** It does not
credit any previously compiled decisions. The proof and replay costs
are unchanged if the saved inputs are unavailable. For a fresh start set `--ready 0`,
giving 9,990.003 CPU-hours under the same generator-rate assumption. With checkpoints
through the end, `--ready 1000000` gives 9,875.970. A [small input collection](million/seeds/manifest.json) reproduces the pilot and selected
late checks. The production kit requires all files through at least year 150,000. The
[regeneration script](million/checkpoints.py) can reconstruct the collection from the
epoch and the supplied change of frame. A cold start covers that work in the serial
term. The Git repository excludes the bulk checkpoint collection.

**Updated inventory.** The [additional validation](reports/external-250000.json)
now supplies another 200 checkpoints through year 250,000. The
[transfer instructions](reports/external/TRANSFER.md) list the complete
1,002 files and how to verify a copy. Both frames at year 150,000 count. Use
`python3 -B cost/estimate.py --ready 250000` if that archive is on the
target machine. This cuts the serial term to 3,000 advances at 102.63
CPU-seconds apiece, or 85.525 CPU-hours. It saves 5.702 CPU-hours,
bringing the total to **9,961.495**. Equivalently, only 21,000 advances
remain including replay. This small change has a larger effect on elapsed
time when workers are waiting for data. With 128 proof workers, the
original elapsed rates and 25% contingency,
`python3 -B cost/calibrate.py reference --ready 250000 --margin 25`
projects 118.41 hours. That is about 14,020 core-hours staggered or
15,270 if reserved at the start. The earlier tables keep the original
inventory so the estimate can be reconstructed as first made.

### Export only the budget calculation

Run this from the repository root at the revision you want to inspect.
The ZIP contains no trajectory files or compiled proof objects. Unpack
it in an empty directory, open `ss9-cost/cost/README.md` and run the
commands there from `ss9-cost/`. The longer studies and the Lean build
instructions stay in the full repository.

```sh
git archive --format=zip --prefix=ss9-cost/ -o ss9-cost.zip \
  HEAD:applications/planetary-stability \
  cost/README.md cost/basis.py cost/estimate.py cost/test_estimate.py \
  cost/calibrate.py cost/test_calibrate.py \
  cost/Allocation.lean cost/calendar/arithmetic.txt \
  cost/calendar/basis.json cost/calendar/calendar.jsonl \
  cost/measurements cost/rebuild cost/clean \
  reports/overlap.json reports/external-200000.json million/view/million.html
```

## How much confidence to put in the rate

The [machine and software record](cost/measurements/environment.json) identifies an AMD
Ryzen 7 7700 running x86-64 Linux, Lean 4.35.0, the Mathlib revision and the SHA-256 of
the [original engine inventory](cost/measurements/engine.json). The baseline is one
timed uncompressed task at the beginning of the trajectory. The number of steps can
change with close encounters, and the time per step depends on the processor and load.

* [Seven separate one-year invocations](cost/measurements/individual-years.json) started
  at years 0, 100000, 124750, 125000, 150000, 177250 and 187000. User plus system CPU
  ranged from 30.18 to 36.47 seconds and averaged 33.069. The later starts establish
  local results. They are useful for timing even though they lack a chain from the epoch.
* In a [later sample on a busier host](cost/measurements/later-sample.txt) the eight
  annual child times for the intervals starting at years 25 through 32 averaged 43.947
  seconds, versus 32.447 for the 25 child times in the first task. These are inner
  timings. Compare like with like and allow for extra worker overhead. A run at 75% of
  both pilot throughputs would cost **13,290 active CPU-hours before contingency**.
* That second [25-year worker](cost/measurements/compact-worker.time) finished the
  interval from 25 to 50 at 1,049.60 + 69.52 = **1,119.12 CPU-seconds**. Its
  [complete worker log](cost/measurements/compact-worker.log.txt) lists 3,238 steps.
  The mean inner time was 42.498 seconds over all 25 years. This task included
  compression as well as a 25-year replay from the epoch. With `--compact-pilot`
  the calculator subtracts the estimated 25 × 0.41052 = 10.263 replay seconds
  to avoid counting them again. It substitutes 1,108.857 for 841.77 in the proof
  term alone. The result is **12,934.830 CPU-hours**, or **16,168.537** with 25%
  contingency. At 128 workers this gives 133.58 hours elapsed and 17,212 allocated
  core-hours under the scheduling assumptions below. Changes in load, task location
  and storage mode occurred together, so this comparison cannot isolate compression
  cost. A completed worker still needs its joins before claiming a longer theorem.
* The older estimate of roughly 590 CPU-years came from [reducing one step](cost/measurements/kernel-step.txt)
  in the Lean kernel, 1,438.58 user CPU-seconds per step extrapolated over roughly 12.9 million
  steps for **100,000 years**. Here the generator is C++ and Rust. Lean compiles its
  integer decision procedure for `native_decide`. This changes both the cost and the
  [trust assumptions](README.md#what-lean-verifies). The separate
  [four-body calculation](../sjsu/native/recorded/README.md) supplies no timing input.

### Repeat of the original 25 years

A fresh uncompressed pilot rebuilt [the four programs](cost/rebuild/programs.json)
on the same processor model and used the same interval. The executable hashes
match. All 25 regenerated [witness digests, pairs of endpoints and compiled
annual proof objects](cost/rebuild/annual.json) match the reference. The
[final import](cost/rebuild/audit.txt) reports the same 25 compiled decisions.
The final theorem source, assumption log and compiled object also match. The
sparse pilot describes only 25 years in its plan, so its plan digest
differs from [stage zero](cost/measurements/stage00.json). The script checks
both plans separately and compares the underlying results.

| Run | Worker CPU s | 250-year generator CPU s | Join CPU s | Projected CPU-hours | With 25% |
|---|---:|---:|---:|---:|---:|
| Original | 841.77 | 102.63 | 0.53 | 9,967 | 12,459 |
| Rebuild under load | [1,128.23](cost/rebuild/worker.time) | [134.53](cost/rebuild/prepare.time) | [0.67](cost/rebuild/join.time) | 13,341 | 16,676 |
| Clean rebuild | [1,146.75](cost/clean/worker.time) | [124.86](cost/clean/prepare.time) | [0.63](cost/clean/join.time) | 13,489 | 16,861 |

Replace all three measured rates in the sum. For the assumed 200,000 years
of available input the generator multiplier is
$(4{,}500{,}000 + 800{,}000)/250 = 21{,}200$. In CPU-hours this gives

```text
(40,000 × 1,128.23 + 21,200 × 134.53 + 66,700 × 0.67) / 3,600 = 13,340.535.
```

Run `python3 -B cost/calibrate.py read cost/rebuild --workers 128 --margin 25`.
The active CPU projection for this run is 33.8% higher than the original.
For a continuously busy core, the repeat projects to 17,935 core-hours with
staggered reservations and 25% contingency. The shared host ran other jobs
during the repeat. Its elapsed times were
1,393.69, 175.03 and 0.85 seconds respectively. With that much waiting, the
same schedule and 25% allowance consume 22,278 billed core-hours if
staggered and 26,192 if reserved immediately, over 203.10 hours. Use the actual node measurements
when available. These observations give no statistical bound on runtime.

The [index](cost/rebuild/measurement.json) retains all the original run
records. It was supplemented after this run with the CPU model, the program
comparison and the annual and join records from the same kit. The distributed
measurement script captures these automatically. No child time is added to
its enclosing timer.

### Clean build of the released code

We rebuilt the 126 solar modules and the executables in a clean directory
from the [published engine sources](https://github.com/scottnarmstrong/KAM-dev/commit/ea4dd1becbae7e065c2325c01b1a1cc0ae969fc9). The only subsequent
change before that commit renamed a helper in two separate stress tests.
It did not affect the timed engine. We followed the
[commands](formal/README.md#reproduce-the-three-timings), including the check
that refuses to time cached results. The [measurement index](cost/clean/measurement.json)
links each timer to the records from that run. Compare
[the three elapsed and CPU times](cost/clean/) using

```sh
python3 -B cost/calibrate.py read cost/clean --workers 128 --margin 25
```

The calculation in seconds for the original checkpoint inventory is

```text
(40,000 × 1,146.75 + 21,200 × 124.86 + 66,700 × 0.63) / 3,600 = 13,488.626 CPU-hours.
```

On continuously busy cores the staggered reservation with 25% contingency
projects to 18,063 core-hours. Using the three elapsed timers instead
(1,475.34, 194.30 and 0.90 seconds) gives a total duration of 225.07 hours,
with the workers starting 41.53 hours after the generator. That would be
23,709 allocated core-hours, or 29,024 if reserved from the outset.

**What matched.** Both rebuilds reproduced the four
[programs](cost/clean/programs.json), the
[25 annual proposals, endpoints, source texts, assumption logs and compiled
proofs](cost/clean/annual.json), and the [final theorem files](cost/clean/result.json)
byte for byte against the reference. The 20-stage calendar from the fresh
production kit also matched the [published calendar](cost/calendar/calendar.jsonl).

**What changed.** The [original inventory](cost/measurements/engine.json)
and those for the [first repeat](cost/rebuild/engine.json) and
[clean build](cost/clean/engine.json) have different digests. The release
splits [the frame change proof](formal/SS9/Join150.lean) into smaller
modules, adjusts other sources for the repository and changes the packaging.
Of the 120 original compiled library modules, 118 have matching `.olean`
digests. The two exceptions are `SS9.Join150` and `SS9L.Reach`. The two
rebuilds match each other on all 126 library modules. [check.py](check.py)
checks those distinctions as well as equality of the generated pilot proofs.

### When the starting points are inside each 250-year interval

The [complete 250-year samples](cost/BLOCKS.md) include all ten start
offsets. In the first interval the workers took **11,847.38 CPU-seconds**
in total. In an independent test near the far end of the run the same
ten tasks took **10,678.74 CPU-seconds**. Each sum includes 1,125 years of
replay. At the original generator and join rates those sums give
**13,265 and 11,966 active CPU-hours** respectively for a million years.
Multiply each by 4,000, add only the serial and join costs, and divide
the total CPU-seconds by 3,600. Adding the 4.5 million replay years
again would charge twice for that work. These are separate projections
of the same calculation. They do not measure throughput under cluster
concurrency. [Timing the same local command twice](cost/BLOCKS.md#timing-the-same-command-twice)
took 10,695.07 CPU-seconds for the full local run including assembly
and 4.92 for reuse. Only the fresh worker times enter this comparison.

The [extra proof through year 275](cost/BLOCKS.md#the-first-production-checkpoint)
also tests the next independent worker against the end of the first
ten. It checks a full second-level join covering 256 annual proofs.
[The import report](reports/boundary/imports.json) identifies the
continuous proof from the epoch and all 275 decisions. We keep this
extra task outside the ten-offset sample to give each offset equal weight.

The [last task of stage 4](reports/edge/README.md) tested the most
expensive replay offset. It advanced 225 years before proving years
249,975–250,000. Using the original proof and generator rates gives
`841.77 + 225 × 0.41052 = 934.137` CPU-seconds. The
[measured task](reports/edge/worker.time) took **946.70 CPU-seconds**,
1.34% more. This is one observation with twice the average replay,
so extrapolating its full cost to all workers would be inappropriate.
Its endpoint matched the archived checkpoint and a
separate Lean proof of the next year. The local join across this
stage boundary gives no proof of motion from the epoch to that date.

## From CPU-hours to a reservation

Each stage costs 493.80 proof CPU-hours including replay and joins, or **617.25 with
25% contingency**. Once the production kit has inputs through year 150,000 and both frames,
use the first 50,000-year proof stage to decide whether to commit the balance. With 128 workers the model gives about
5.2 hours for this proof stage. For 100,000 years with the starting files ready,
the first two stages total 987.60 CPU-hours before contingency, or 1,234.50 with
25% added. No 50,000-year Lean stage has been timed end to end.

For a **170,000-year** intermediate goal the [exact stopping schedule](reports/milestones/README.md)
uses three full stages and 20,000 years of the fourth. It projects
**1,678.915 active CPU-hours** at the original rates or **2,274.198**
at the clean rebuild rates, with inputs through 200,000 already available.
Run `python3 -B million/milestone.py 170000` or add `--rates cost/clean`.
The procedure reproduced the [275-year proof](reports/milestones/verified.json).
Lean also checked the [conditional composition for 170,000 years](reports/milestones/README.md#lean-check-before-requesting-time).
It still needs proofs of all 23 pieces. The calculation at 170,000
years remains a plan. The [six checks of composition](reports/milestones/README.md#which-interval-proofs-are-still-required)
show how the requirements change with the stopping date. For a full
million years, [the Lean implication](reports/milestones/conditional-1000000/Milestone.txt)
takes three stage proofs leading to the frame change and 17 more
after it. These premises are the work the estimate is meant to pay for.

For elapsed time, the calculator schedules tasks in order in waves of at most the worker
count. A wave finishes after its slowest offset. Join levels run in successive waves.
A stage waits for the preceding proof stage and its own last checkpoint. A separate
generator advances the input files in order, concurrently with the proof workers.
With 25% contingency that generator alone needs about **114 hours**. Dividing the CPU
total by 128 would miss waits for those files.

| Proof workers + one generator | Elapsed hours | Start workers after | Core-hours if staggered | Core-hours from time zero |
|---:|---:|---:|---:|---:|
| 64 | 207.79 | 0 h | 13,412 | 13,412 |
| 96 | 136.37 | 0 h | 13,205 | 13,205 |
| 128 | 119.23 | 15.33 h | 13,413 | 15,375 |
| 256 | 116.63 | 64.68 h | 13,415 | 29,972 |

All rows include 25% contingency, 200,000 years of available inputs, one core per worker
and the generator only while it is active. Staggering shifts the entire worker reservation
until there is enough input to avoid gaps. Days here mean 24 hours of execution. Queue
delays, whole-node rounding, idle siblings, a generator needing a dedicated node, storage,
failed work, library builds, final assembly, independent replay and data transfer can add
cost. A scheduler may charge for allocated cores even when they are idle.

### When you have only this Git checkout

The [production kit](million/kit/bundle.py) needs the entire sequence
of checkpoints through year 150,000 and both frames at that date.
The few input files here suffice for the timing pilot. If a separate
archive is unavailable, the [cold start instructions](formal/README.md)
regenerate the missing inputs. Use `--ready 0` in that case.

The amount of serial work is 1,000,000 × 0.41052 / 3,600 = **114.033
CPU-hours** at the reference rate. The first 150,000 years take
17.105 of those hours. Production must wait at least that long. The
model allows the remaining 850,000 years to be generated during the
proof. For example, `python3 -B cost/estimate.py --ready 0 --workers 64 --margin 25`
gives 12,487.504 active CPU-hours. The first production inputs take
21.38 hours, the calculation ends at 229.17 hours and the staggered
reservation costs 13,441 core-hours. A reservation from time zero
costs 14,809. These are models of continuously busy cores.

For a completely general starting inventory of $R$ years at a stage
boundary, price the start of stage $i$ (numbering from 1) using the
number of years of input that must have been generated by then,

$$
\max(0,\max(150{,}000, 50{,}000 i) - R).
$$

This formula enforces both the minimum for the production kit and
the requirement to have all data for stage $i$. Use the larger of
that input time and the finish time of the previous proof stage.
The minimum affects short initial inventories only. The original
200,000-year estimate above already meets it.

### CPU time and elapsed time on a reserved core

The table above models a continuously busy core. The three original timers also give
elapsed seconds of 879.18, 108.46 and 0.56 for the worker, generator and join.
`python3 -B cost/calibrate.py reference --workers 128 --margin 25` reports both
calculations. Substituting these **elapsed** times into the scheduling model gives
125.94 hours from start to finish, with a possible 17.30-hour delay before reserving
workers. This works out to 14,027 core-hours staggered or 16,241 from time zero.
Those figures explain the first two rounded requests at the top. They include the 25%
allowance. Do not add them to the CPU sum. Time spent waiting for a shared processor
can differ substantially on a dedicated node.

### How to calibrate on the target cluster

The [reproduction guide](formal/README.md#reproduce-the-three-timings) gives a complete
recipe for a **sparse pilot**. The steps below describe how to cross-check the
historical timing on a **production kit** with every saved input. Use `benchmark`
in the sparse kit. Production scheduling is disabled there.


1. Pin the toolchain and engine, record CPU model, compiler flags and allocated cores, and
   limit each worker to one thread. Use a fresh output directory to avoid timing cached
   results. Run at the intended number of workers per node. Check both CPU and wall time.
2. These commands apply inside a **fresh production kit**, in its own work directory. Run `./run check` to find the last included year and
   `./run plan 0` to initialize the proof stage. Time `./run work 0 0 0`, then
   `./run work 0 1 0`. For the generator, time the first 250 years **beyond** the
   included inputs. The historical kit ended at 150,000 and used
   `./run prepare 150250`. For a fresh kit through 200,000, use
   `/usr/bin/time -v ./run prepare 200250`. An earlier target or a previously
   generated input can succeed without generating anything. Check that the new
   record gives the intended start and end. Also try nonzero offsets, a late
   checkpoint and a compressed task. Confirm successful exits and check the
   step counts, endpoints, hashes and proof assumptions.
3. For an aligned worker taking `W` CPU-seconds and a 250-year generator taking `G`,
   set `--speed` to `841.77/W` and `--generator-speed` to `102.63/G`. Use numerical
   values. The worker speed also scales replay and joins. If those rates differ,
   replace the corresponding terms in the four-row calculation. For example, for
   three-quarters throughput on both jobs, run

   ```sh
   python3 -B cost/estimate.py --speed 0.75 --generator-speed 0.75 --margin 25
   ```

4. Check the first stage, then compare observed wall time, total CPU and billed
   core-hours separately. Keep the ability to resume from successful tasks. The pilot
   worker reached 613,976 KiB maximum resident set size in GNU time and about 281 MB
   of scratch for an annual task. Start by testing 4 GiB RAM and 2 GiB local scratch
   per worker and measure concurrent peaks, especially for joins. At 1,857,168
   compressed bytes per 25-year task and 127,040 per join the simple storage estimate
   is 82.8 GB. Allow room for archives, inputs and final assembly, for instance 150 GB
   plus scratch at first, then revise from a full stage.

One copy of every temporary proposal would total **92.02 TB** over the run
at the original rate, from 2,300,542,570 bytes × 40,000 tasks. They
are handled one year at a time and discarded. This is a volume of
generated data, separate from the capacity to reserve. See
[the longer measurements](cost/BLOCKS.md#distinguishing-temporary-files-from-retained-proofs)
for actual sample sizes.

## What must succeed before claiming the result

The [integer summaries](reports/ledger/README.md) through 250,000 years
can be checked by the Lean kernel in minutes. This verifies the entries
and their arithmetic constraints. Read [the actual types](reports/ledger/Joint170Import.txt)
to see the remaining hypotheses. A summary is insufficient to dispense
with any of the 40,000 proof tasks.

The [numerical surveys](million/README.md) make a full run plausible.
Their drivers used 6,096.77 and 11,731.18 CPU-seconds. They supply no timing
inputs to this estimate. The inverse frame
norm peaked near 562.25 million at year 963,496.296875, below the working limit of
649.995 million but with only 13.50% of that cap left.
[Testing an increase of 20%](formal/million/pilots/README.md#how-much-room-is-left-in-the-frame-test)
would put 141 of the 34,000 sampled blocks over the cap. The
[short physical proofs](formal/million/pilots/README.md#ten-thousand-independent-short-proofs)
also passed at all 10,000 tested starts. Each covers 1/128 year in its
own initial box. These tests do not certify the motion across the gaps. Separate local Lean checks passed the [peak year](reports/local-963496/record.json)
and the [final year](reports/local-999999/record.json). Each starts at an independently
constructed state. A [longer separate test](cost/late/statement.txt) now
covers 250 consecutive years from its own independent start. These are
useful tests of the method at late dates.

Two limits matter here. The largest absolute [entry of a Rust inverse](reports/survey/recovery/entries.json)
in 9,400 samples used 63.50% of the individual-entry limit. Its date was
year 986,000. The 13.50% margin above concerns the **sum** along a row.

An [additional stress test](reports/survey/stress/README.md) checks
a line through the numerical and integer matrices at each of 401 dates
from 150,000 through 250,000. A sufficient inverse bound held in Lean
out to 375 times the difference. Extending the earlier 1,000-fold claim
to the new dates would be false. Lean checked two counterexamples to
that extrapolation. These are deliberately exaggerated perturbations.
The dated inputs themselves passed. None of these trials gives a
probability of success, a bound on future divergence or a price for retries.

The million-year theorem requires validated annual files
covering every tick from the epoch, consistent adjacencies, the exact change of frame
at 150,000, and a successful final composition and assumption audit. A late failure
could require subdivision, a new frame or a new estimate. The budget excludes the
optional census of Pluto crossings, the exoplanets and a backward integration.

There is now a separate [test of a million compiled decisions](reports/README.md#what-one-million-compiled-decisions-tell-us).
It uses the *numerical table* at the epoch and each anniversary.
A [fresh run](reports/survey/annual/default.json) compiled all 400 groups
and their final assembly at the default Lean limits in 5,617.99 CPU-seconds.
That includes 43.26 seconds for the join and 18.03 for the first import.
The [earlier test](reports/survey/annual/timing.json) of the join alone
took 77.43 CPU-seconds followed by 31.54 to import the result.
All 401 object and assumption digests agreed.
The two final statements share a million assumptions from
compiled tests. This is evidence that Lean can handle an assumption
list of this length. It tells us little about reading a million annual
proof records or proving the continuous motion between samples.
These measurements do not enter the four cost terms.

**Past one million years.** The released schedule and the final implication
end at a million. Extending them needs a new bound on accumulated errors,
a plan for any further frame changes and another check of the force and
orbital margins. The [conditional comparisons](reports/external/README.md#conditional-estimates-beyond-the-last-date)
describe possible budgets for error from year 250,000 onward. They require hypotheses about future
steps that these calculations cannot establish. Neither a linear runtime
estimate nor a stability guarantee for a longer interval follows from
the measured pilot.
