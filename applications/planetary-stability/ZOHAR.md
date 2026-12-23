# Why we estimate 10,000 CPU-hours for one million years

**Allocation note for Zohar and anyone reproducing the estimate.** At the original
pilot rates, one forward million Julian years of the spatial ten-body Newtonian
model [SS9-1969](README.md#the-ten-body-claim) comes to **9,967 active CPU-hours**.
That is the basis for the rounded **10,000**. A 25% contingency gives **12,459**.
A [repeat of the same proof under load](#repeat-of-the-original-25-years) gave
identical proof objects but slower timings, implying **13,341 active CPU-hours**
or **16,676** with the same contingency.

**For a cluster request**, first time the [pilot](formal/README.md#reproduce-the-three-timings)
on a target node at the intended concurrency. With 128 proof workers, a separate
generator, staggering and 25% contingency, the following are different scenarios
for one calculation. Choose the row that matches the node. Do not add the rows.

| Conditions | Estimated allocated core-hours | Rounded request |
|---|---:|---:|
| Original elapsed rates, staggered | 14,027 | 15,000 |
| Original elapsed rates, all workers reserved immediately | 16,241 | 17,000 |
| Repeated pilot CPU rates, dedicated busy cores, staggered | 17,935 | 18,000 |
| Repeated pilot elapsed rates, shared processors, staggered | 22,278 | 23,000 |

If the machine is unknown, make the first 50,000 years a decision point.
The [reservation model](#from-cpu-hours-to-a-reservation) explains why the
total charge can exceed the sum of active CPU times.

The expensive measurement was a **completed 25-year Lean proof task**. A separate numerical
test reached one million years. The full million-year Lean certificate is still open. These
numbers estimate the work to produce it, conditional on successful checks at roughly the
observed cost. There is no claim of a bound on runtime or a guarantee of success.

## Reproduce the estimate on a laptop

From `applications/planetary-stability`, with Python 3.10+ and no packages or network access,

```sh
python3 -B cost/estimate.py
python3 -B cost/test_estimate.py
python3 -B cost/calibrate.py reference --workers 128 --margin 25
python3 -B cost/calibrate.py read cost/rebuild --workers 128 --margin 25
python3 -B cost/test_calibrate.py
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

To repeat the experiment, follow the [build and measurement instructions](formal/README.md#reproduce-the-three-timings).
The [calibration tool](cost/calibrate.py) runs the proof on the target node and
substitutes its own three measurements. For the historical schedule see
[the actual 20 stages](cost/calendar/calendar.jsonl) and the [calendar check](cost/calendar/conditional.json).
Run `python3 -B check.py` to compare each stage with the calculator. Its
106,700 scheduled tasks are 40,000 proof workers and 66,700 joins. The 4.5 million
replayed years are measured in years of C++ computation, without a second Lean check.

## Four numbers to add

| Work | Count | Pilot CPU-seconds per unit | CPU-hours |
|---|---:|---:|---:|
| Make witnesses and prove 25 years at a time | 40,000 tasks | 841.77 | 9,353.000 |
| Recover each task's starting state and frame | 4,500,000 replay years | 0.41052 | 513.150 |
| Combine annual proofs within stages | 66,700 joins | 0.53 | 9.820 |
| Advance the saved checkpoints from 200,000 to 1,000,000 | 800,000 years | 0.41052 | 91.227 |
| **Sum before rounding individual rows** | | | **9,967.196** |

The whole calculation by hand is

```text
[(40,000 × 841.77) + ((4,500,000 + 800,000) × 102.63 / 250)
                   + (66,700 × 0.53)] / 3,600
= 35,881,907 CPU-seconds / 3,600
= 9,967.196388… CPU-hours.
```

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

The [200,000-year run](reports/external-200000.json) supplies the baseline pool of
checkpoints. Its existence saves only the first 200,000 years of serial generation.
**Every one of the million years still needs a Lean proof.** The proof and replay costs
are unchanged if the saved inputs are unavailable. For a fresh start set `--ready 0`,
giving 9,990.003 CPU-hours under the same generator-rate assumption. With checkpoints
through the end, `--ready 1000000` gives 9,875.970. A [small input collection](million/seeds/manifest.json) reproduces the pilot and selected
late checks. The production kit requires all files through at least year 150,000. The
[regeneration script](million/checkpoints.py) can reconstruct the collection from the
epoch and the supplied change of frame. A cold start covers that work in the serial
term. The Git repository excludes the bulk checkpoint collection.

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
when available. Two observations provide no statistical bound on runtime.

The [index](cost/rebuild/measurement.json) retains all the original run
records. It was supplemented after this run with the CPU model, the program
comparison and the annual and join records from the same kit. The distributed
measurement script captures these automatically. No child time is added to
its enclosing timer.

## From CPU-hours to a reservation

Each stage costs 493.80 proof CPU-hours including replay and joins, or **617.25 with
25% contingency**. If the first 50,000 years of inputs are available, that stage is
a useful stop for a decision on the balance. With 128 workers the model gives about
5.2 hours for this proof stage. For 100,000 years with the starting files ready,
the first two stages total 987.60 CPU-hours before contingency, or 1,234.50 with
25% added. No 50,000-year Lean stage has been timed end to end.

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

## What must succeed before claiming the result

The [numerical surveys](million/README.md) make a full run plausible.
Their drivers used 6,096.77 and 11,731.18 CPU-seconds. They supply no timing
inputs to this estimate. The inverse frame
norm peaked near 562.25 million at year 963,496.296875, below the working limit of
649.995 million but with less than 20% spare capacity. A sampled pass cannot certify the
unsampled real trajectory. Separate local Lean checks passed the [peak year](reports/local-963496/record.json)
and the [final year](reports/local-999999/record.json). Each starts at an independently
constructed state. The million-year theorem requires validated annual files
covering every tick from the epoch, consistent adjacencies, the exact change of frame
at 150,000, and a successful final composition and assumption audit. A late failure
could require subdivision, a new frame or a new estimate. The budget excludes the
optional census of Pluto crossings, the exoplanets and a backward integration.
