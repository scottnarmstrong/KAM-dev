# What changes when we time all ten offsets

The [10,000 CPU-hour estimate](../ZOHAR.md#four-numbers-to-add) extrapolates
one 25-year worker that starts right on a saved checkpoint. These two
experiments check the cost of **all ten** starting offsets up to 225 years.
Each proves one 250-year interval of the spatial ten-body problem.

| Source | Initial state | Claim | Steps | Compiled decisions |
|---|---|---|---:|---:|
| [First 250 years](early/statement.txt) | SS9-1969 epoch | A single proof starting at the specified epoch | 32,351 | 250 |
| [Last 250 years](late/statement.txt) | [Independent state](late/left.txt) at label 999,750 | A local proof through label 1,000,000 | 32,307 | 250 |

Both statements include the $10^{-32}$ initial box and the full
[distance and axis conclusions](../README.md#the-ten-body-claim).
The local box is centred on the state decoded from that file.
**The two proofs cannot be joined.** Neither proof supplies the intervening
years or identifies the initial point of the second with the result of
following the first. The [older 250-year run](../reports/previous-250-theorem.txt)
also starts at the epoch.

### Which checker produced each record

The proof from the epoch, including the [extension to year 275](#the-first-production-checkpoint),
used the [original production engine](measurements/engine.json).
The other 250-year proof used the [clean rebuild](clean/engine.json).
Read the value of `engine.signature` in the [early](early/plan.json)
and [late](late/plan.json) plans and compare it with the SHA-256 of
the corresponding inventory file. A production kit can reuse an
existing proof archive only with the same engine and plan.

The [reproduction tests](../ZOHAR.md#clean-build-of-the-released-code)
rebuilt the first 25 annual decisions with the released sources.
All 25 proof objects agreed byte for byte with the original. The
remaining 250 annual decisions in the longer epoch proof were made
using the original kit. A new kit should generate its own proofs.

## Read the evidence

From `applications/planetary-stability` run the following. They read records
and require only Python 3.10+ and its standard library.

```sh
python3 -B cost/blocks.py
python3 -B cost/blocks.py --ready 250000 --margin 0
python3 -B cost/test_blocks.py
```

[blocks.py](blocks.py) reconstructs the million-year estimates below. It
also verifies all 500 annual records against their logs, checks that
adjacent endpoints agree within each interval, and checks both
declarations and their exact assumption lists. It rejects a reordered
sequence, a missing year, a changed endpoint and a different assumption
name in [test_blocks.py](test_blocks.py). These are checks on the
recorded output. The original computations made the compiled decisions.

## Ten process times, in CPU-seconds

| Offset | Years from epoch | First interval | Years by local label | Last interval |
|---:|---|---:|---|---:|
| 0 | 0–25 | [841.77](measurements/worker.time) | 999,750–999,775 | 1,133.6908 |
| 25 | 25–50 | [1,119.12](early/slot1.time) | 999,775–999,800 | 1,117.5915 |
| 50 | 50–75 | [1,173.00](early/slot2.time) | 999,800–999,825 | 1,129.9096 |
| 75 | 75–100 | [1,204.72](early/slot3.time) | 999,825–999,850 | 1,121.4020 |
| 100 | 100–125 | [1,226.01](early/slot4.time) | 999,850–999,875 | 1,158.5764 |
| 125 | 125–150 | [1,256.14](early/slot5.time) | 999,875–999,900 | 1,104.4002 |
| 150 | 150–175 | [1,277.86](early/slot6.time) | 999,900–999,925 | 1,057.9231 |
| 175 | 175–200 | [1,249.29](early/slot7.time) | 999,925–999,950 | 959.7539 |
| 200 | 200–225 | [1,268.96](early/slot8.time) | 999,950–999,975 | 980.4403 |
| 225 | 225–250 | [1,230.51](early/slot9.time) | 999,975–1,000,000 | 915.0554 |
| **Sum** | | **11,847.38** | | **10,678.7432** |

* For the first interval, offset 0 reuses the original uncompressed
  [worker](measurements/worker.time). The other nine timers cover individual
  compressed `./run work 0 0 i --compact` invocations. Each includes user
  and system CPU from GNU time. The [run log](early/work.txt) also shows
  reuse on retries. We exclude those retries. The first interval therefore
  combines measurements from different times and two storage modes.
* For the last interval, the [local run](late/work.txt) was a single
  `./run local 999750 1000000 --compact` operation.
  [dispatch.py](../million/kit/dispatch.py) records differences of
  `time.process_time()` plus user and system CPU time of terminated
  child processes, including each worker's descendants. We use only the
  ten level-zero entries. The [outer timer](late/local.time) includes
  all ten workers, the higher joins, setup and final assembly. Its
  10,695.07 CPU-seconds cross-check the inner measurements and are **not**
  added to the sum.
* In each case the [early](early/annual.json) and [late](late/annual.json)
  annual timings are already included in the worker times. Compare
  [first](early/plan.json) and [last](late/plan.json) plans to see which
  starts each worker has to reconstruct. [Early](early/packs.json) and
  [late](late/packs.json) list byte counts and digests for every group
  of 25. The raw proposal files were temporary.

### Timing the same command twice

The [repeat log](late/recheck.txt) shows ten reused worker packs and
17 reused joins. The [repeat timer](late/recheck.time) is only **4.92
CPU-seconds**, including 1.55 seconds for the new final import.
It checked saved records and reimported the same object with the
same assumptions. It ran no new annual decisions.

In contrast, the first pass measured 10,678.7432 seconds for the workers
and 7.8088 seconds for the 17 join commands. The rest of the 10,695.07
seconds includes setup, auditing the tree and building and importing
the local theorem. For a fresh pilot always start with an empty
output directory. The [restart test](test_blocks.py) verifies both
records, then substitutes the cached log as a worker measurement and
requires the calculator to reject it.

## Extrapolate without double counting

Let $S$ be one of the two sums in the table. Divide a million years
into 4,000 intervals of 250 years. Each set of ten workers has already
replayed the intervening $0 + 25 + \cdots + 225 = 1{,}125$ years to
reach its starting points. **Multiplying $S$ by 4,000 already charges
all 4,500,000 replay years.** There is no separate replay term here.

For a 16-way join costing $J$ CPU-seconds and a 250-year advance costing
$G$ CPU-seconds, with 200,000 years of available inputs, compute

```text
active CPU-hours = (4,000 × S + 66,700 × J + 3,200 × G) / 3,600
```

The final term covers only the missing 800,000 years of checkpoints.
If all files through 250,000 are available that multiplier becomes
3,000. The [join count](../ZOHAR.md#3-joins-are-a-small-but-separate-contribution)
is the one from the full schedule. We do not extrapolate the particular
joining trees or final imports in these two small experiments.

| Ten-worker sample | Generator and join sample | $G$ (s) | $J$ (s) | Active CPU-hours | With 25% |
|---|---|---:|---:|---:|---:|
| First | [Original](measurements/) | 102.63 | 0.53 | 13,264.8 | 16,581.0 |
| First | [First repeat](rebuild/) | 134.53 | 0.67 | 13,295.8 | 16,619.7 |
| First | [Clean rebuild](clean/) | 124.86 | 0.63 | 13,286.4 | 16,608.0 |
| Last | [Original](measurements/) | 102.63 | 0.53 | 11,966.3 | 14,957.9 |
| Last | [First repeat](rebuild/) | 134.53 | 0.67 | 11,997.3 | 14,996.6 |
| Last | [Clean rebuild](clean/) | 124.86 | 0.63 | 11,987.9 | 14,984.9 |

Changing both the time interval and machine load makes it impossible to
attribute the difference to orbital dynamics alone. These rows are
sensitivity checks for an allocation. They give no success probability
or runtime bound. A target-node benchmark at realistic concurrency
remains the best way to estimate billed time.

## Run the two experiments again

Each experiment takes several CPU-hours on one core. Use a fresh kit
to measure a full interval. Run the
[first ten production tasks and the prefix check](../million/kit/README.md#a-short-run-on-the-production-grid)
on a kit with inputs for stage zero. The first 25 records here had already been
compressed for reuse by the historical kit. For a fresh measurement use
`--compact` on all ten tasks. Set `early_kit` to the absolute path
of the unpacked production kit. These Bash commands use sequential
tasks to simplify the example. For a test with concurrent workers,
keep the output of each command separate and concatenate the logs in
index order once the tasks have completed.

```sh
set -eu
export LC_ALL=C LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
out=$(mktemp -d)
echo "$out"
(cd "$early_kit" && ./run check && ./run plan 0)
for i in {0..9}
do
  (cd "$early_kit" && /usr/bin/time -v -o "$out/slot$i.time" \
    ./run work 0 0 "$i" --compact > "$out/slot$i.txt")
done
(cd "$early_kit" && ./run prefix 250 && ./run prefix 250)
python3 -B cost/blocks.py --scope early --collect "$early_kit" "$out/early"
cp "$out"/slot{0..9}.time "$out/early/"
cat "$out"/slot{0..9}.txt > "$out/early/work.txt"
python3 -B cost/blocks.py --scope early --read "$out/early"
```

Use a pilot or production kit built with `--trial 999750` for the
separate local experiment. In the following commands `late_kit` is
its absolute path. Keep the same `out` or use a new temporary directory.

```sh
(cd "$late_kit" && ./run check)
(cd "$late_kit" && /usr/bin/time -v -o "$out/local.time" \
  ./run local 999750 1000000 --compact > "$out/work.txt")
(cd "$late_kit" && /usr/bin/time -v -o "$out/recheck.time" \
  ./run local 999750 1000000 --compact > "$out/recheck.txt")
python3 -B cost/blocks.py --scope late --collect "$late_kit" "$out/late"
cp "$out/local.time" "$out/work.txt" "$out/recheck.time" "$out/recheck.txt" "$out/late/"
python3 -B cost/blocks.py --scope late --read "$out/late"
```

The second local invocation checks existing results, including the final import.
To run the decisions afresh, use a separate empty work area.
The collection command reads the proof and pack files in a **trusted**
kit and writes a new record directory. Compare the historical
[epoch import](early/verified.json), [local record](late/record.json)
and the [epoch](early/assumptions.txt) and [local](late/assumptions.txt)
assumption lists. To add a calculation using generator and join rates
from a [target-node calibration](../formal/README.md#reproduce-the-three-timings),
append `--rates "$work/records"` to either read command. That changes
$G$ and $J$ only. The sample supplies $S$ directly.

## Timing the first 15 joins

The original 0.53 CPU-seconds came from one uncompressed join of 16
annual decisions. We also [timed 15 complete joins](joins/records.json)
in compact storage. The calculation used a fresh copy of the kit and
the ten saved packs from the initial 250 years. These joins cover years
0 to 240. The next join cannot finish until year 256.

Their enclosing timers sum to **16.79 CPU-seconds**. Individual times
range from [0.78](joins/join2.time) to [1.66](joins/join14.time),
with a mean of 1.1193. Each includes launching the worker, reading
the compressed inputs, constructing and checking a proof, writing the
result, and checking the new pack. [joins.py](joins.py) checks the
15 jobs, their exact annual inputs, boundaries, step counts, pack
sizes and timers. It excludes the separate collection of the records.
The inner process times are already in the enclosing timers.

The first level has 20 × 3,125 = 62,500 joins. Keeping the original
worker, generator and upper-level rates, substitute the measured mean
for that level only.

```text
9,967.196388… + 62,500 × (16.79 / 15 − 0.53) / 3,600
  = 9,977.428 CPU-hours.
```

Applying that mean to all 66,700 joins gives 9,978.115 CPU-hours. These
are sensitivity calculations. The join size grows with the level.
For one actual observation at the second level see below.

Run the checks from the application directory. The first two commands
read the saved records. For the third, use the completed `early_kit`
and `out` from the reproduction steps above. It needs room for a
temporary copy and the original ten compact packs. `TMPDIR` can be
set to local scratch.

```sh
python3 -B cost/joins.py
python3 -B cost/test_joins.py
python3 -B cost/joins.py --measure "$early_kit" --folder "$out/joins" --prefix "$out/early"
```

## The first production checkpoint

We [continued the initial proof](../reports/boundary/statement.txt)
for another 25 years. The [eleventh task](../reports/boundary/worker.txt)
starts at year 250 directly from the second saved checkpoint. Its
[outer timing](../reports/boundary/worker.time) was 1,120.28 CPU-seconds.
It has zero years of replay, as does the very first task. This extra
timing is a separate observation of a 25-year worker and has no weight
in the ten-offset example. All reported work starts in the same 1969
epoch for the initial chain.

The [annual records](../reports/boundary/annual.json) make it possible
to compare the first new left endpoint with the last right endpoint
in [the first 250 years](early/annual.json). The files are equal, and
the proof procedure checked their agreement. Two new 16-way joins
cover years 240 to 256 and 256 to 272. The first therefore includes
the checkpoint boundary. Their outer timers were
[1.20](../reports/boundary/join15.time) and
[0.72](../reports/boundary/join16.time) CPU-seconds.

A [complete second-level join](../reports/boundary/upper.txt) then
combines 16 of those 16-year proofs into one proof of 256 years.
It took [0.74 CPU-seconds](../reports/boundary/upper.time). The
full schedule uses $20 \times 196 = 3{,}920$ second-level jobs.
Replacing the proxy at that level alone changes the 9,967.196 estimate
by `3,920 × (0.74 − 0.53) / 3,600 = +0.229` CPU-hours. Using both the
15-join mean on level one and this single observation on level two gives
**9,977.657 active CPU-hours**. The highest two levels still use the original
proxy on 280 jobs. Neither sample captures the size of the largest
joins or the cost of the final proof assembly.

The [composition record](../reports/boundary/composition.json) links
the 256-year proof, the next 16-year proof and the three annual proofs
through year 275. [Both imports](../reports/boundary/imports.json) give
**35,590 accepted steps and 275 compiled decisions** in one continuous
proof from the epoch. The [assumption lists](../reports/boundary/assumptions.txt)
name all those decisions. The first 250 years are already part of
these 275 years. The proof of two crossings
[on that shorter interval](../reports/survey/prefix/statement.txt)
has a different conclusion.

[boundary.py](boundary.py) reads these records without running
numerical or Lean computations. Its [tests](test_boundary.py)
introduce changes to the common endpoint, the ordering of incoming
proofs, the terminal date, an object digest and a decision name.
Each of these must be rejected.

```sh
python3 -B cost/boundary.py
python3 -B cost/test_boundary.py
```

For the additional worker and joins, use a trusted **production kit**
that has just finished `./run prefix 250` and the matching `out/early`
directory. This performs new work in the kit. The prefix limit on the
optional starter stays at 250 years.

```sh
python3 -B cost/boundary.py --measure "$early_kit" --folder "$out/boundary" --prefix "$out/early"
python3 -B cost/boundary.py --folder "$out/boundary" --prefix "$out/early"
```

The first invocation refuses to use previously computed outputs for
the timed tasks. It measures the four calls to `./run work 0 LEVEL SLOT --compact` at `(0,10)`, `(1,15)`, `(1,16)` and `(2,0)`. It checks all
275 annual objects and 18 joins, then uses the production
[composition procedure](../million/kit/conclusion.py) for the final
statement. To recheck the existing objects and repeat the imports while
retaining the original timers, replace `--measure` with `--collect`.

## Distinguishing temporary files from retained proofs

The [worker](../formal/native/cluster.py) records the exact byte
length of each temporary `proposal.txt`. It keeps the digest and
proof files after checking. The 25 such files from the original
worker add up to 2,300,542,570 bytes. At that rate the proof tasks
produce **92.02 TB** of proposals over a million years. The [first
250 years](early/annual.json) and [independent late interval](late/annual.json)
give two further estimates below.

| 250-year sample | Total proposal bytes | Largest annual scratch reading in bytes | Process peak in KiB | Bytes in ten compressed packs | Proposal TB per million years | Retained GB including estimated joins |
|---|---:|---:|---:|---:|---:|---:|
| First | 23,228,177,885 | 285,517,728 | 615,780 | 18,792,596 | 92.91 | 83.64 |
| Last | 23,790,610,345 | 291,554,606 | 626,780 | 18,866,080 | 95.16 | 83.94 |

Use 4,000 times each sample's total proposal bytes and divide by
$10^{12}$. For the last column multiply the ten compressed packs
by 4,000, add 66,700 × 127,040 bytes for joins as in the
[original model](../ZOHAR.md#how-to-calibrate-on-the-target-cluster),
then divide by $10^9$. The estimates exclude the checkpoint archive,
scratch, temporary pack fragments, retries, libraries and final assembly.

One worker consumes proposals in sequence. The cumulative TB estimate
is **neither peak disk use nor a measurement of physical disk traffic**.
File caching, generated compiler output, separate reads and other
temporary files also matter. The annual memory and scratch columns
are recorded maxima, without a bound for larger jobs. Keep `TMPDIR`
on node-local storage and measure the high-water mark with all workers
on the node active. A slow shared filesystem could change the timings.
Start with a short allocation and verify the site-specific charging
and storage rules before scaling up.

## Moving a proof to a kit with the same engine

The [transfer record](../reports/transfer/transfer.json) lists the
digest of every exported pack. The ten worker packs and 15 join
packs total **20,910,084 bytes**. A separate [record](early/verified.json)
identifies the first 250 years. Only digests and evidence from the
run are in this repository. A fresh proof supplies the actual packs.

We exported these files and checked the export before packaging it.
A different engine was [rejected](../million/kit/bundle.py) by the
identity check. With the original engine, [the replay](../reports/transfer/replay.txt)
regenerated **23,228,177,885 bytes** of proposals. For each of the 250
years the size, digest, step count and both endpoints matched.
The replay, verification and installation took
[360.34 CPU-seconds](../reports/transfer/replay.time).
The [installed proof](../reports/transfer/verified.json) and
[next import](../reports/transfer/import.txt) report the same root,
theorems, proof object and assumption digests as the originals.

This optional command uses C++ and Rust to regenerate the **witnesses**
and reuses saved compiled decisions. The 4.5 million years of replay in
the budget advance a C++ state to the next start without emitting any
witnesses for those years. A fresh worker generates its own proposals
and also runs all the Lean decisions. These three measurements answer
different questions. The 360.34 seconds are not a term in the estimate.

To try the transfer after [the first ten tasks](#run-the-two-experiments-again),
use the same `early_kit`, an empty workspace and the matching complete
[checkpoint archive](../formal/README.md#preparing-all-the-starting-points).
Set `checkpoints` to the directory containing `early` and `later`.
The example uses a production archive through 200,000 years.

```sh
dest=$(mktemp -d)
python3 -B million/export_prefix.py "$early_kit" "$dest/seed" --years 250
python3 -B million/export_prefix.py "$early_kit" "$dest/seed" --years 250 --audit
python3 -B million/kit/bundle.py "$early_kit/engine" 200000 "$dest/same.tar.gz" \
  --checkpoints "$checkpoints" --starter "$dest/seed"
(
  cd "$dest"
  sha256sum --quiet -c same.tar.gz.sha256
  tar -xzf same.tar.gz
  cd ss9-million
  ./run check
  /usr/bin/time -v ./run starter --replay
  ./run prefix 250
  ./run check
)
```

Keep the kit and the proof inputs under the same provenance controls
as a Lean build. Binary digests can detect a change relative to a
trusted manifest. Recomputing the compiled decisions requires running
the original tasks in an empty work directory.

## Timing the replay loop inside the worker

The original budget used a 250-year checkpoint advance to estimate the
time spent getting to a worker's start date. We also [measured the
actual operation](replay.py). In [the worker](../formal/million/paths.py)
the first C++ argument after the checkpoint is the number of ticks
to advance without emitting data. The [loop](../formal/native/emit.cpp)
takes the same steps the normal worker would take. It starts emitting
polynomials only after that loop.

We requested just one emitted tick so we could check the result.
Each GNU time file measures the emitter, **including** startup,
reading the file and that extra tick. A separate Rust process encoded
the output. [Each left endpoint](replay/records.json) must have the
digest of the corresponding annual proof for the [initial](early/annual.json)
or the [independent late](late/annual.json) sample. This last comparison,
the Rust process and all Lean checks are outside the six timers.

| Years to advance | Ticks | Fixed scheme from epoch, CPU-s | Adaptive scheme from year 999,750, CPU-s |
|---:|---:|---:|---:|
| 25 | 3,200 | [16.59](replay/fixed-25.time) | [12.97](replay/adaptive-25.time) |
| 125 | 16,000 | [80.20](replay/fixed-125.time) | [63.70](replay/adaptive-125.time) |
| 225 | 28,800 | [145.15](replay/fixed-225.time) | [114.08](replay/adaptive-225.time) |

Use the pooled cost per year for each scheme. The three timed advances
sum to 375 years, so the two rates are
`241.94 / 375 = 0.645173` and `190.75 / 375 = 0.508667` CPU-seconds per year.
The fixed scheme applies to 500 intervals through year 125,000.
The adaptive scheme applies to the remaining 3,500 intervals.
Each interval accounts for 1,125 years of replay. A sensitivity
calculation for the replay term alone is

```text
(562,500 × 241.94 / 375 + 3,937,500 × 190.75 / 375) / 3,600
  = 657.163 CPU-hours for replay.
9,967.196388… − 513.150 + 657.163 ≈ 10,111.209 active CPU-hours.
```

Only the replay term changes in this calculation. The samples come
from two dates on a shared machine. Treat these rates as a test of
sensitivity to that term. They give no bound on future costs. The
ten-worker totals measured above already include replay.

To read these records and test the arithmetic, use

```sh
python3 -B cost/replay.py
python3 -B cost/test_replay.py
```

For fresh timings use the [pilot engine](../formal/README.md#reproduce-the-three-timings)
and restored seeds. This takes several CPU-minutes. Give the
measurement a new output directory. Reading the results compares
the endpoints against the archived ones, which requires the same
deterministic proposals as the reference programs.

```sh
python3 -B million/checkpoints.py "$work/inputs"
python3 -B cost/replay.py --measure "$work/engine" --inputs "$work/inputs" \
  --folder "$work/replay"
python3 -B cost/replay.py --folder "$work/replay"
```

## Timing the serial generator at three more dates

We checked the generator rate separately from the cost of replay inside
a proof job. The original timer spans years 150,000 to 150,250. For
these three additional measurements [generator.py](generator.py) times
only the single-threaded C++ `advance` process, including its startup
and output. The [binary digest](clean/advance.json) identifies the
same program for all three. Input verification, the subsequent Rust
encoding and the cost of checking the Lean proofs lie outside these timers.

| Generator start | End | Years | Steps | Half steps | CPU-seconds |
|---:|---:|---:|---:|---:|---:|
| 249,750 | 250,000 | 250 | 32,000 | 0 | [109.01](generator/249750.time) |
| 963,250 | 963,497 | 247 | 31,987 | 742 | [105.68](generator/963250.time) |
| 999,750 | 1,000,000 | 250 | 32,307 | 614 | [102.41](generator/999750.time) |

Half steps are included in the step count. The middle test stops after
247 years to match the end of the [independent year containing the largest
surveyed inverse norm](../reports/local-963496/leaf.json). The last run
ends at the [final independent proof](../reports/local-999999/leaf.json).
Both start from independent numerical seeds. Their encoded endpoints
agree with the corresponding local Lean proof inputs. The first run
starts from the [external archive](../reports/checkpoints-250000.json).
Its binary endpoint agrees byte for byte with that archive.

In the first run the integer positions, frame, step counts, `B` fields
and all `SQUARE`, `NODES` and `TAIL` fields agree with the archived
calculation. Two fields per 25-year block differ. In the
[frame diagnostics](../validate/vertices.hpp), `C` bounds the row sum
of an approximate inverse and `E` measures its residual. Both depend
on the floating-point proposal used by that program. This comparison
checks the matching endpoint separately from those diagnostics. The
new run does not replace the original logs.

The [trial records](generator/trials.json) give **317.10 CPU-seconds
for 747 years**, or 0.424497992 per year after weighting by length.
For the original inventory of 200,000 years, changing only serial
generation gives `800,000 × (317.10 / 747) / 3,600 = 94.333` CPU-hours
and **9,970.303** overall. The replay and worker studies above price
different operations. In particular, the ten-worker estimates already
include replay. Do not add a separate replay correction to them.

To check the published measurements from the application directory, run

```sh
python3 -B cost/generator.py
python3 -B cost/test_generator.py
```

To retime all three with a [newly built kit](../million/kit/README.md)
and an empty output directory name, allow about six CPU-minutes. Skip
the first command if the selected seeds are already restored.

```sh
python3 -B million/checkpoints.py "$work/inputs"
python3 -B cost/generator.py --measure "$work/ss9-million" \
  --inputs "$work/inputs" --output "$work/gen"
python3 -B cost/generator.py --output "$work/gen"
```

## Was the pilot unusually easy?

The pilot took 3,230 accepted steps for 3,200 ticks. Every time the
solver uses two half steps for one tick, the step count increases by one.
The [full distribution](calendar/steps.json) comes from all 10,000
consecutive 25-year records in the [external logs](../reports/ledger/README.md).
[steps.py](steps.py) checks their digests, dates and half-step counts
and verifies the sums against the Lean records where available.

| Interval in years | Blocks | Accepted steps | Fewest per block | Most per block |
|---|---:|---:|---:|---:|
| 0–125,000 | 5,000 | 16,143,438 | 3,215 | 3,243 |
| 125,000–150,000 | 1,000 | 3,212,460 | 3,204 | 3,224 |
| 150,000–200,000 | 2,000 | 6,407,529 | 3,200 | 3,216 |
| 200,000–250,000 | 2,000 | 6,400,272 | 3,200 | 3,202 |

The mean is 3,216.3699. Of these blocks, 2,189 exceed the pilot count.
The two largest start at years 3,725 and 8,900. The 11 blocks in the
275-year Lean proof match the first 11 external step counts individually.
The [last worker of stage 4](../reports/edge/README.md) and the last
external block both use 3,200 steps. The ten blocks of the independent
late proof match the separate C++ test starting at year 999,750. Matching step counts alone cannot certify any path.

If the worker time were proportional to the number of accepted steps,
the observed prefix would need 136,301 fewer steps than 10,000 copies of
the pilot. Keeping the last 750,000 years at the pilot count and leaving
the other three cost terms unchanged would give

```text
9,967.196388… − 9,353 × 136,301 / (40,000 × 3,230)
= 9,957.329 CPU-hours.
```

This is a sensitivity calculation. A worker also pays for startup,
input and output, proof compilation and other work. Even a 1% change
in the worker time applied to every job moves the total by **93.53
CPU-hours** at the original rate. The measured variation in worker
timings is much larger than the effect of this step-count adjustment.
To reproduce the table and calculation, run

```sh
python3 -B cost/steps.py | cmp - cost/calendar/steps.json
```
