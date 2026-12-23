# Planetary stability

**The ten-body numerical test reached one million years. The new Lean checker
has proved the first 275 years from the epoch.** A separate Lean proof
covers 250 years starting from a numerical state labelled year 999,750.
It does not connect that state to the epoch. The external interval
calculation reached 250,000 years. A proof of the ten-body model for 170,000 years or one million
years in Lean remains open.

[How we get 10,000 CPU-hours](ZOHAR.md) · [Calculation in JSON](cost/calendar/basis.json) · [Arithmetic in Lean](ZOHAR.md#check-the-arithmetic-in-lean) · [Raw timing files](cost/measurements/) ·
[Two numerical checks](million/README.md) · [External validation](continuation/README.md) ·
[Evidence and qualification of each result](reports/README.md) ·
[Rebuild the proof and run a cluster pilot](formal/README.md) ·
[Mathematical notes](notes/README.md) · [Data and credits](NOTICE.md)

## Read this first for a cluster request

The estimate covers one million years **forward** for the Sun and nine other masses.
A 25-year task took 841.77 seconds of CPU including witness generation and Lean checks.
Multiplying by 40,000 gives 9,353 CPU-hours. Replaying from saved inputs, generating the
remaining checkpoints and joining the proofs bring it to **9,967.196 CPU-hours**
with the original 200,000-year inventory. Adding 25% contingency brings
the estimate to **12,459 active CPU-hours**. At the original rates a staggered
reservation of 128 workers plus a generator would take about five days. Recalibrate on
the target nodes before committing the full allocation.

Two [repeats on a busier host](ZOHAR.md#repeat-of-the-original-25-years)
reproduced all 25 proof objects. Their rates project to **13,341 and 13,489
active CPU-hours** before contingency. The [250-year timing study](cost/BLOCKS.md)
covers every replay offset. At the original generator and join rates its
two worker samples give **13,265** and **11,966** active CPU-hours.
These are alternative estimates for the same job. See the [allocation table](ZOHAR.md#planning-an-allocation)
for estimated charges including waits. Under a hard cap of 10,000 active
CPU-hours the original timing leaves only about 33 CPU-hours to spare.
The [worker time limit](ZOHAR.md#would-a-strict-limit-of-10000-active-cpu-hours-suffice)
explains how to check the cap using measurements on the intended cluster.

From this directory the following commands check the published records and reproduce
the estimate in seconds using Python 3.10+ and its standard library.
The first command gives the number, the second checks it independently
and the rest check the reports and test the calculators. For a minimal
copy, see the [short guide](cost/README.md) and [ZIP instructions](ZOHAR.md#export-only-the-budget-calculation).
The [standalone Lean file](cost/Allocation.lean) checks the budget
arithmetic and thresholds under the stated rates. It needs no Mathlib.

```sh
python3 -B cost/estimate.py
python3 -B cost/basis.py | cmp - cost/calendar/basis.json
python3 -B check.py
python3 -B -m unittest discover -s cost
```

The full checkpoint archive is separate from Git. If you have the
[1,002 files through year 250,000](reports/external/TRANSFER.md),
add `--ready 250000` to the first command for **9,961.495 CPU-hours**.
With only this checkout use `--ready 0` for **9,990.003 CPU-hours**.
Both prices use the original rates without contingency. The amount of
serial generation changes. Every year still needs a proof.

The [Lean sources and worker programs](formal/) allow a fresh run of the three
timed tasks. See the [build guide](formal/README.md#reproduce-the-three-timings)
for the commands and the [worker guide](million/kit/README.md) for running
independent tasks, resuming after interruptions and auditing joins.

The [interactive calculator and charts](million/view/million.html) and the
[Kepler-47 orbital viewer](exoplanets/kepler47/view/kepler47.html) are self-contained.
Download each HTML file and open it locally. [This guide](million/view/README.md)
walks through the allocation scenarios. The displayed trajectories are numerical
samples. The proof statements specify what holds between samples.

## What has been checked

| System and interval | Type of evidence | What it establishes |
|---|---|---|
| Ten bodies, [1,000,000 years](reports/observations.json) | Numerical integration and compiled Lean checks of a finite table | 256,000,000 time steps from the epoch. The table meets the sampled bounds. Connecting every interval to the exact solution remains open. |
| Ten bodies, [150,000 to 1,000,000](reports/variations.json) | Numerical test of the variational equations | 108,800,000 steps. The largest observed inverse frame norm was 562.25 million at year 963,496.30. The working cap is 649.995 million. |
| Ten bodies, [170,000](reports/external-170000.json) and [200,000](reports/external-200000.json) years | External interval validation | 21,922,591 and 25,763,427 accepted steps. A separate [crossing analysis](reports/radial-200000.json) counts 1,462 transverse exchanges of radial order between Neptune and Pluto. |
| Ten bodies, [250,000 years](reports/external-250000.json) | External interval validation | 32,163,699 accepted steps, including the previous 200,000 years. A [separate check](reports/radial-250000.json) counts 1,782 transverse exchanges. |
| Ten bodies, [275 years](reports/boundary/statement.txt) | Lean with compiled decisions, new `SS9L` test | 35,590 steps from the epoch and 275 decisions. The [first checkpoint and two join levels](cost/BLOCKS.md#the-first-production-checkpoint) agree. |
| Ten bodies, [250 years](cost/early/statement.txt) | Lean with compiled decisions, new `SS9L` test | From the specified epoch, 32,351 steps and 250 decisions prove the distance and axis bounds below. [Additional decisions](reports/survey/prefix/statement.txt) prove two exchanges of Neptune and Pluto's radial order. |
| Ten bodies, [250 years](reports/previous-250.txt) | Lean with compiled decisions, earlier `SS9N` test | A chain from the epoch with 32,351 steps and 250 decisions. This uses the earlier tolerances and conclusion. |
| Ten bodies, [25 years](cost/measurements/verified.json) | Lean with compiled decisions, new `SS9L` test | The stronger distance and axis statement below. A [further decision](reports/first-25-crossing.json) gives exactly one transverse exchange of Neptune and Pluto's radial order. |
| Ten bodies, [10,000 short proofs](formal/million/pilots/README.md) | Lean with compiled decisions | Each proof covers 1/128 year from its own state. The 4,001 regular dates run from the epoch through the million-year label. The other 5,999 came from a stress test. |
| Ten bodies, [999,750 to 1,000,000](cost/late/statement.txt) | Local Lean proof with 32,307 steps and 250 decisions | The same bounds hold for an independent initial box at the last 250-year checkpoint. |
| Ten bodies, [963,496 to 963,497](reports/local-963496/) and [999,999 to 1,000,000](reports/local-999999/) | Two local Lean proofs from independent initial conditions | One year near the peak inverse norm and the final year passed with 128 and 131 steps. Neither proof connects the interval to the 1969 epoch. |
| [Kepler-47](#kepler-47), 250 years | Lean with compiled decisions and a separate external calculation | Both stars and all three planets stay in disjoint radial shells. |
| [HR 8799](#hr-8799), a constructed orbit | Mathematical arguments and external interval calculations | Local confinement of small spatial perturbations of a specified resonant configuration. |

The pilot, both initial 250-year proofs and the 275-year proof overlap.
The longest continuous Lean proof from the epoch covers **275 years**.
It used the original production engine. The [comparison of engines](cost/BLOCKS.md#which-checker-produced-each-record)
explains exactly which runs were repeated using the published sources.
The external trajectory supplies candidate data for further proofs. Its interval estimates
use their own comparison argument and initial radius. At [250,000 years](reports/external/README.md) the maximum
reported deviation of a **Jacobi** semimajor axis from its initial value is about 0.6141%.
The Lean target below instead uses fixed **heliocentric** reference values.

Lean also [checks the integer summaries](reports/ledger/README.md)
through 250,000 years. The printed motion statements for these records
take additional step data as hypotheses. This distinction matters for
both the status of the 170,000-year question and the price of reaching
one million years. See the [milestone plans](reports/milestones/README.md)
for the tasks and estimated costs to reach 100,000 or 170,000 years.

## The ten-body claim

[SS9-1969](inputs/model.json) fixes the masses and 54 heliocentric position and velocity
components at JD 2440400.5 TDB. The [input conversion](src/model.py) treats the decimal
values as exact rationals. A Julian year has 365.25 days. The ten spatial point masses
interact by all 45 Newtonian pair forces. The Sun moves. Earth and the Moon form one
mass at their barycentre. The other systems use their specified Horizons centres.
The model omits relativistic forces and additional bodies. The initial box accounts for
tiny perturbations in this mathematical model. Astronomical measurement uncertainties
are much larger.

For the specified initial data and each initial relative state within $10^{-32}$ in
the component maximum norm, in AU and AU per Julian year, the target is existence and
uniqueness on the whole closed interval. In the barycentric frame the mass centre and
total momentum stay zero. At **every real date** all ten bodies are distinct and the
following bounds hold.

| Body | Distance from Sun in AU, strict | Reference semimajor axis in AU |
|---|---:|---:|
| Mercury | 0.27 to 0.51 | 0.387 |
| Venus | 0.67 to 0.78 | 0.723 |
| Earth–Moon | 0.93 to 1.08 | 1.000 |
| Mars | 1.24 to 1.80 | 1.524 |
| Jupiter | 4.60 to 5.90 | 5.203 |
| Saturn | 8 to 11 | 9.553 |
| Uranus | 17 to 22 | 19.220 |
| Neptune | 28 to 32 | 30.115 |
| Pluto | 27 to 52 | 39.485 |

All 36 distances between the orbiting masses are strictly between 0.14 and 86 AU,
with a stronger lower bound of 13 AU for Neptune and Pluto. Each instantaneous relative
two-body energy is negative. The heliocentric osculating semimajor axis lies between
97% and 103% of the reference in its row. In terms of the Sun-relative position $q$,
velocity $v$ and combined gravitational parameter $\mu$, this axis is
$1/(2/|q|-|v|^2/\mu)$. The table describes the conclusion already obtained for the
275-year proof and sought for the full million.

## What Lean verifies

1. C++ computes proposed polynomial arcs and a moving frame for variations of the
   54-dimensional state. Rust proposes approximate inverses and can shorten the
   coefficient lists while preserving endpoints. These programs supply witnesses.
2. Lean proves an implication from explicit finite inequalities to control of the
   continuous motion. They bound the force residual, derivatives, invertibility and
   accumulated error. For each file Lean's `native_decide` runs the integer tests
   compiled from Lean via C. The C++ and Rust programs cannot authorize a failed test.
3. Proofs of neighbouring intervals must agree at the common endpoint. One year is
   128 ticks with optional subdivision. The general theorem `SS9L.Size.million`
   requires two continuous chains spanning ticks 0 to 19,200,000 and 19,200,000 to
   128,000,000, together with the verified change of frame at year 150,000. The
   interface requires the same state on both sides. A proof started at a late
   numerical state establishes a local result only.
4. The [pilot assumption report](cost/measurements/assumptions.txt) lists
   `propext`, `Classical.choice`, `Quot.sound` and 25 compiler decisions.
   This verification trusts Lean, its compiler, the C toolchain, runtime including
   big-integer arithmetic, and the provenance of the imported modules. A fresh
   import checks the assembled statement and assumption list. Repeating the
   arithmetic requires rerunning the decisions.

The [planar four-body SJSU proof](../sjsu/native/recorded/README.md) already covers
a million years in each direction for its own data. The ten-body project adapts the
method and requires separate proof inputs. This application is independent of the
core KAM build.

## Kepler-47

See the [external calculation](exoplanets/kepler47/README.md) and [Lean proof guide](formal/k47/README.md).
Two stars A and B and planets b, d and c interact through all ten spatial pair forces.
The [input](exoplanets/kepler47/table7.txt) consists of the 35 entries of
[Orosz et al., Table 7](https://arxiv.org/pdf/1904.07255#page=53) at BJD 2454965.000.
The [250-year Lean statements](reports/kepler47-theorem.txt) use 500 compiled
decisions for 256,000 steps. With fixed masses and a component radius of $10^{-24}$
in units of a quarter AU and a quarter AU per Julian year, each body stays in one
strict shell around the centre of mass of the **two stars**.

| A | B | b | d | c |
|---:|---:|---:|---:|---:|
| 0.020–0.023 AU | 0.057–0.063 AU | 0.227–0.338 AU | 0.627–0.773 AU | 0.864–1.061 AU |

The separation exceeds 0.034 AU even when two different bodies are compared at
independently chosen dates in that moving frame. A [first-year Lean count](reports/kepler47-crossings-K47Survey.txt)
gives 49, 7, 2 and 1 transverse passages of the projected positive ray for the binary
and the three planets. The [external 250-year calculation](reports/kepler47-250.json)
gives tighter bounds and counts of 12,259, 1,902, 490 and 302 respectively.
A [second 250-year Lean proof](reports/kepler47-250-crossings/statement.txt)
now establishes all four counts together with the shell bounds for the
same five-body system. It uses 250 compiled decisions, one per year.

## HR 8799

This is a distinct [five-body problem](exoplanets/hr8799/README.md). A constructed planar solution with a return
up to rotation in about 412.96 years is close to a published fit. In a spatial
24-dimensional box about the [specified centre](exoplanets/hr8799/twist/focus/center.json),
[explicit comparisons](exoplanets/hr8799/stability/basic.json) give confinement
for a million years **each way** at component radius $10^{-14}$ and ten billion
years each way at $10^{-16}$. The units are 36 AU and 5.50607305577 Julian years.
The smaller box allows about 0.54 mm per position component. These external results
concern a constructed model with fixed masses. Neither this model nor the Kepler-47
calculation covers the observational uncertainty of a planetary system.

## Notes and scope of review

These technical notes are under construction. AI assisted with the writing and checks.
The [mathematical notes](notes/README.md) are unrefereed. The statement summaries
here were compared with the listed sources and run records. Lean checks the
formal arguments under their [reported assumptions](#what-lean-verifies).
The prose and external analyses have separate status. There is no claim of
formal verification of every numbered display in a note.

## Errata and deviations

We report zero errata and one model choice for each of the three input sources.
See [sources and adaptations](NOTICE.md) and the [three entries](docs/ERRATA-AND-DEVIATIONS.md).
