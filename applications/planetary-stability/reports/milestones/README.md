# Stopping a cluster run at a chosen date

The longest continuous proof from the epoch here is [275 years](../boundary/statement.txt).
The longer dates below are **plans**. They start at the epoch, retain
all 45 pair interactions and use the same test for every annual proof.
Completing a row replaces the shorter rows it contains.

## CPU-hours to a milestone

The columns use the three sets of timings in [the main calculation](../../ZOHAR.md).
They show estimated active CPU-hours at a starting inventory of 200,000 years
of input files. Each figure includes the scheduled proof tasks, the replay
of their start offsets, production joins and any further input generation.
The last column adds 25% to the clean rebuild estimate. Final assembly
and scheduler charges have the same exclusions as the main calculation.

| Forward years | Worker tasks | Join tasks | Original pilot | First repeat | Clean rebuild | Clean with 25% |
|---:|---:|---:|---:|---:|---:|---:|
| [50,000](plan-50000.json) | 2,000 | 3,335 | 493.798 | 661.048 | 668.882 | 836.102 |
| [100,000](plan-100000.json) | 4,000 | 6,670 | 987.597 | 1,322.095 | 1,337.764 | 1,672.205 |
| [170,000](plan-170000.json) | 6,800 | 11,337 | 1,678.915 | 2,247.562 | 2,274.198 | 2,842.748 |
| [200,000](plan-200000.json) | 8,000 | 13,340 | 1,975.194 | 2,644.191 | 2,675.528 | 3,344.410 |
| [250,000](plan-250000.json) | 10,000 | 16,675 | 2,474.694 | 3,312.712 | 3,351.346 | 4,189.183 |
| [1,000,000](plan-1000000.json) | 40,000 | 66,700 | 9,967.196 | 13,340.535 | 13,488.626 | 16,860.782 |

If you have the [archive through 250,000](../external/TRANSFER.md),
the fifth stage needs no further serial input generation. The
[corresponding plan](ready-250000.json) costs **2,468.992 active CPU-hours**
at the original rates. All 10,000 proof tasks and 16,675 joins remain.

From the application directory, use Python 3.10+ and the standard
library. [milestone.py](../../million/milestone.py) only prints a plan
and a price when invoked this way. It accepts positive multiples of
25 years up to a million. Use `--rates` with records from your
[calibration](../../formal/README.md#reproduce-the-three-timings)
and `--ready` with the actual checkpoint inventory, in multiples of
50,000. The [clean example](clean-170000.json) uses the third set of timers.

```sh
python3 -B million/milestone.py 100000
python3 -B million/milestone.py 170000
python3 -B million/milestone.py 170000 --rates cost/clean
python3 -B million/milestone.py 250000 --ready 250000
python3 -B million/milestone.py 1000000 --ready 250000
python3 -B million/test_milestone.py
```

## Why the 170,000-year estimate is 1,679 CPU-hours

Three full stages get to year 150,000. The last 20,000 years require
800 more proof tasks and groups of 16, 256 and 4,096 years. Only
groups entirely before the cutoff are included in the partial stage.

* There are $3 \times 2{,}000 + 800 = 6{,}800$ tasks of 25 years each.
* There are $680 \times 1{,}125 = 765{,}000$ years of replay,
  priced as 3,060 generator advances of 250 years.
* There are $3 \times 3{,}335 + 1{,}250 + 78 + 4 = 11{,}337$
  scheduled joins. The three terms for the partial stage come from
  rounding down $20{,}000/16$, $20{,}000/256$ and $20{,}000/4{,}096$.
* The production plans require the full fourth stage of **inputs**
  through year 200,000. We assume they are already available.
  The last 30,000 years of that stage need no annual decisions
  for this milestone.

```text
(6,800 × 841.77 + 3,060 × 102.63 + 11,337 × 0.53) / 3,600
  = 1,678.914558… active CPU-hours.
```

A reserve of 25% brings this to 2,098.643 CPU-hours at the original
rates. Stopping here would save 296.279 CPU-hours compared with taking
the entire fourth stage at those rates. Continuing later can reuse
the finished production tasks. The 6,800 [summary records](../ledger/README.md)
already checked in Lean are smaller objects with a different meaning.
They supply no discount on the 6,800 worker tasks.

## Lean check before requesting time

After the [pilot build](../../formal/README.md#reproduce-the-three-timings)
even the sparse kit can check the **implication** for an exact stop.
The following command needs a new destination.

```sh
python3 -B million/check_plan.py 170000 "$work/ss9-million" "$work/terms170000"
```

The [driver](../../million/check_plan.py) checks each root address
against the worker's grid. The [Lean source](conditional-170000/Milestone.txt)
makes all 23 pieces explicit. Three paths reach the frame change at
150,000 and 20 reach the cutoff from there. Lean checks the join
expressions used by the production code and the frame interface on
that schedule. The [import](conditional-170000/ImportMilestone-assumptions.txt)
lists the three standard assumptions for each theorem. Inspect both
**the types and the assumptions** when evaluating these results.

* `Milestone.ofParts` requires 23 proofs of `Size.Part` with the given
  dates and common endpoints.
* `Milestone.ofYears` requires `a.ready y` for **each** year below
  170,000. This means that step counts and accepted input bytes
  must exist for that year's endpoints in a common [schedule](../../million/kit/Annual.lean).

A clean printed assumption list does not discharge either set of
arguments. No production pack is generated by this command.
The [record](conditional-170000/conditional.json) includes the source
and object digests for the particular check we ran.

### Which interval proofs are still required

The same command works for every date in the price table. These links
show the theorem types that Lean checked. The last column gives the
digest of each source, object and assumption log, including a new
import of `Milestone.ofParts` and `Milestone.ofYears`. Every row still
requires the corresponding interval proofs.

| End year | Required paths in `ofParts` | Years for which `ofYears` requires `ready` | Compilation record |
|---:|---:|---:|---|
| [50,000](conditional-50000/Milestone.txt) | 1 | 0–49,999 | [record](conditional-50000/conditional.json) |
| [100,000](conditional-100000/Milestone.txt) | 2 | 0–99,999 | [record](conditional-100000/conditional.json) |
| [170,000](conditional-170000/Milestone.txt) | 23 | 0–169,999 | [record](conditional-170000/conditional.json) |
| [200,000](conditional-200000/Milestone.txt) | 4 | 0–199,999 | [record](conditional-200000/conditional.json) |
| [250,000](conditional-250000/Milestone.txt) | 5 | 0–249,999 | [record](conditional-250000/conditional.json) |
| [1,000,000](conditional-1000000/Milestone.txt) | 20 | 0–999,999 | [record](conditional-1000000/conditional.json) |

The 170,000-year row has more inputs than the million-year row
because it stops inside the fourth stage. The 20 smaller pieces of
that partial stage are used in place of its single full-stage proof.
For one million years the first three stage proofs reach the frame
change at 150,000. Seventeen more extend the path in the second
frame. The [join expression](conditional-1000000/Milestone.txt) uses
18 ordinary joins and the frame-change rule. Its type verifies how
completed stages would imply the goal. The cost estimate counts the
66,700 joins *within* stages. The final combination across stages and
the import of all compiled assumptions remain outside the estimate.

## Which tasks to run

Use a [production kit](../../million/kit/README.md) with `--compact`,
one process per worker, and the same trusted engine for all tasks.
Set `kit` to the absolute path of the unpacked `ss9-million` directory.
First check the kit, prepare all the inputs and initialize each
stage as described in the worker guide. For a full stage use the usual
2,000, 3,125, 196, 13 and 1 slots at levels zero through four.
The [170,000-year schedule](plan-170000.json) uses full stages
0, 1 and 2, followed by these slots of stage 3.

| Level | Slot indices inclusive | Count |
|---:|---|---:|
| 0 | 0 to 799 | 800 |
| 1 | 0 to 1,249 | 1,250 |
| 2 | 0 to 77 | 78 |
| 3 | 0 to 3 | 4 |
| 4 | none | 0 |

For each slot in the kit directory use
`./run work 3 LEVEL SLOT --compact` with the indicated integers.
Run disjoint slots concurrently within each level. Finish a level
before starting the next one. Use `./run audit-stage I --compact`
for **complete** stages only.

From the application directory, after those jobs have finished, run

```sh
python3 -B million/milestone.py 170000 --kit "$kit" --out "$work/check170000"
python3 -B million/milestone.py 170000 --kit "$kit" --out "$work/check170000" --audit
```

The first command requires an unused destination. The second requires
the results of the first command. Both inspect all required compact
packs and use the [production assembly](../../million/kit/conclusion.py).
There are 20 remaining pieces in the partial stage. Their lengths are
4 × 4,096, 14 × 256 and 2 × 16 years. They have to join each other
and the earlier proof across the verified frame change at 150,000.
The driver checks the dates, endpoint data, source and object digests,
assumption lists, child dependencies and step counts. The theorem
itself must still compile and pass an independent import.
Use a separate allocation for this work. For a cutoff at a multiple
of 50,000 the usual `./run finish` and `./run audit` are sufficient.

## What has run

The [275-year plan](plan-275.json) used 11 worker tasks, 17 joins at
level one and one at level two. Replacing `170000` by `275` and using
a new output directory runs the same procedure with the
[measured tasks](../../cost/BLOCKS.md#the-first-production-checkpoint).
The [result](verified.json) combines 256, 16, 1, 1 and 1 years. Its
[initial import](assemble.txt) and [second import](audit.txt) give
identical theorem and assumption digests to the separate
[275-year assembly](../boundary/imports.json). The [assembly](assemble.time)
and [audit](audit.time) took 8.56 and 5.17 CPU-seconds here, after the
worker and join tasks had finished. Neither time is a measurement
of the cost of a long final assembly.

With only those packs available, requests for [300 years](refused-300.txt),
[170,000 years](refused-170000.txt) and [one million years](refused-1000000.txt)
all stopped at the first missing worker. Changing 275 to 276 in a
temporary copy of the theorem source also [failed the audit](changed.txt).
The [tests](../../million/test_milestone.py) cover all 1,999 interior
cutoffs in a stage and reproduce the four million-year cost terms.
The partial procedure beyond the frame change has no completed
long physical proof to test yet.
