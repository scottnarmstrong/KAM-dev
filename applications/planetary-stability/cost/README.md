# Reproduce the 10,000 CPU-hour estimate

**The original estimate is 9,967.196 active CPU-hours**, rounded to
10,000 for one forward million Julian years of the full Newtonian
ten-body model SS9-1969. It prices an attempt at a Lean certificate.
The million-year continuous proof remains open. See the
[full note for Zohar](https://github.com/scottnarmstrong/KAM-dev/blob/main/applications/planetary-stability/ZOHAR.md)
for the scope, limits, late tests and instructions for timing a target node.

## Download just the estimate

If you already have this directory or the budget ZIP, skip to
[Run locally](#run-locally). To get the same files from GitHub
without checking out the full KAM library, use a fresh directory
and a version of Git with partial clones and sparse checkout.
These commands print the commit ID for your records and leave
you in the application directory. Keep that ID with the result.

```sh
git clone --depth 1 --filter=blob:none --no-checkout \
  https://github.com/scottnarmstrong/KAM-dev.git ss9-audit
cd ss9-audit
printf '/applications/planetary-stability/%s\n' \
  cost/README.md cost/basis.py cost/estimate.py cost/test_estimate.py \
  cost/calibrate.py cost/test_calibrate.py \
  cost/Allocation.lean cost/calendar/arithmetic.txt \
  cost/calendar/basis.json cost/calendar/calendar.jsonl \
  cost/measurements cost/rebuild cost/clean \
  reports/overlap.json reports/external-200000.json million/view/million.html \
  | git sparse-checkout set --no-cone --stdin
git checkout
git rev-parse HEAD
cd applications/planetary-stability
```

The files below `applications/planetary-stability/` occupy about
one megabyte. Git also stores its own metadata. The commands
below work offline after this checkout.

## Run locally

From the directory **containing** `cost/`, with Python 3.10+ and
no network, additional packages, Lean installation or simulation data,
run

```sh
python3 -B cost/estimate.py
python3 -B cost/test_estimate.py
python3 -B cost/basis.py | cmp - cost/calendar/basis.json
```

The first command reports the four terms. Add `--json` and read
`projection.cpu_hours` and `projection.cpu_by_component` for automatic
use. The second runs seven tests. The last independently enumerates the
[calendar](calendar/calendar.jsonl) in integer centiseconds and checks
the result against [basis.json](calendar/basis.json). A match produces
no output. Paths in that JSON file are relative to the application
directory. For an interactive version, open
[the calculator](../million/view/million.html) offline.

## Reconstruct the original figure

Each timer below reports user and system CPU time in seconds.
The original [25-year task](measurements/verified.json) completed
3,230 accepted steps and 25 annual decisions. C++ and Rust prepare
the data. Lean checks the inequalities by `native_decide`. The
[assumptions](measurements/assumptions.txt) show the trust in compiled
Lean evaluation. There are 40,000 proof tasks regardless of how many
physical cores execute them.

| Timer | User + system | Units priced |
|---|---:|---|
| [Proof task](measurements/worker.time) | 821.53 + 20.24 = 841.77 | 1,000,000 / 25 = 40,000 tasks |
| [Generate 250 years](measurements/prepare.time) | 102.10 + 0.53 = 102.63 | 18,000 units of replay and 3,200 of serial generation |
| [Join up to 16 proofs](measurements/join.time) | 0.35 + 0.18 = 0.53 | 20 × (3,125 + 196 + 13 + 1) = 66,700 joins |

1. The proof timer starts at a saved checkpoint. Ten tasks start at
   offsets 0, 25, …, 225 from each saved date. Their offsets sum to
   1,125 years. Across 4,000 intervals that gives 4,500,000 **replay**
   years, or 18,000 units of the generator timer. No Lean test is
   repeated for these extra years.
2. The original [inventory](../reports/external-200000.json) supplies
   checkpoints for 200,000 years. Serial generation covers another
   800,000 years, or 3,200 units. The proof term still covers the full
   million. With the later 250,000-year inventory use `--ready 250000`.
3. Each of 20 stages begins with 50,000 annual decisions. Grouping by
   16 and rounding up at every level gives the four join counts above.

```text
(40,000 × 841.77 + (18,000 + 3,200) × 102.63 + 66,700 × 0.53) / 3,600
= 35,881,907 CPU-seconds / 3,600
= 9,967.196388… active CPU-hours.
```

## Optional Lean check of the arithmetic

From the same directory, with Lean 4.35.0 already installed, run

```sh
elan run leanprover/lean4:v4.35.0 lean cost/Allocation.lean
```

This [short calculation](Allocation.lean) needs only the standard
Lean distribution. Keep the nine `.time` files in place. The
`#guard` commands check the task names, exit status and user plus
system times when the file is loaded. These file checks run separately
from the proofs. Compare the output with [the six assumption
reports](calendar/arithmetic.txt). Each theorem is free of axioms.
The CPU times are premises of the calculation. [basis.py](basis.py)
checks all 18 user and system times in the Lean source against the
nine timers. One test moves a centisecond from system to user time
in each timer. The source check catches all nine changes even though
the totals stay the same. The Lean file proves the arithmetic and the worker limits
under these rates. It makes no claim that the orbital calculation
will succeed or finish on budget.

## Before requesting time

Allowing 25% gives **12,459** active CPU-hours at the original rate.
Two repeats of the same proof under load project to **13,341** and
**13,489** before contingency. These are alternative rates for the
same work. To inspect them, run

```sh
python3 -B cost/calibrate.py reference --workers 128 --margin 25
python3 -B cost/calibrate.py read cost/rebuild --workers 128 --margin 25
python3 -B cost/calibrate.py read cost/clean --workers 128 --margin 25
python3 -B cost/test_calibrate.py
```

An allocation is charged in core-hours, potentially including idle
time. For 128 proof workers and a separate generator the original
elapsed rates, staggered start and 25% reserve give about 14,027
allocated core-hours. Actual charges depend on the cluster. The
estimate excludes initial builds, final assembly, independent
verification and failed work. Time a pilot on the intended nodes
and review costs after the first 50,000-year stage.
