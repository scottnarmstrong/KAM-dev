# Can we allow a large timing error and still prove confinement?

**26 December 2026 · Ten-body system · The long-time estimate is open**

Consider a box of **1 km per position component and 1 mm/s per velocity
component**. All 54 heliocentric coordinates can vary at once. We chose
these round numbers to test a proof strategy. They do not represent a
measured confidence region for an ephemeris. The masses and force law stay
fixed.

Lean proves that the whole box starts inside the coarse safe domain. It also
proves that 19 scalar inequalities along the motion would give [the original physical conclusion](../formal/SS9L/SizeResult.lean)
for a million years forward. **We do not have a proof of those inequalities
over time.** This is separate from [reusing the existing certificate](WIDER.md)
for a much smaller box.

## Why allow timing error?

A small change in orbital period can put a planet far ahead of its predicted
position while leaving its orbital size and shape nearly unchanged. A proof
that requires positions to track one orbit pays for that difference. To see
how much, we used two sets of saved tangent data. We asked how far each
position component would move **to first order** under a change of up to
one metre in each position and one metre **per Julian year** in each velocity.
This diagnostic uses smaller inputs than the benchmark above.

| Saved data | Largest component response | After removing the component along each body's velocity | Ratio |
|---|---:|---:|---:|
| 1,001 dates to 250,000 years | 27,580 km | 33.5 km | 823 |
| 1,001 dates to 1,000,000 years | 136,486 km | 138.5 km | 985.5 |

These are maxima of absolute row sums over sampled dates and components,
before and after instantaneous orthogonal projection. Different rows can
achieve their maxima at different times with different starting perturbations.
The [calculation](tools/pilot.py) measures a geometric effect. It cannot
turn independent time shifts of the planets into solutions of the equations.
Relative phase matters for conjunctions, resonances and subsequent forces.

As a check, the first data set gives a position gain of 19.40 million at
its last date, inside the [external derivative interval](../reports/external/exact/report-250000-sensitivity.json)
of 18.92 to 19.88 million (rounded). The two data sets have 49 dates in
common. The largest discrepancy between the position derivative matrices,
measured in the maximum absolute row sum relative to the archive, was 0.17%. See [the numerical record](evidence/pilot.json).

## What Lean proves

Write $q,v$ for heliocentric position and velocity and $\mu$ for the
two-body gravitational parameter. The [tests](SS9Wide/Elements.lean) use

$$
\alpha=\frac{2}{|q|}-\frac{|v|^2}{\mu},\qquad
e^2=1-\alpha\,\frac{|q|^2|v|^2-(q\cdot v)^2}{\mu}.
$$

For each of the nine orbits we bound $|a_{\rm ref}\alpha-1|$ and $e^2$.
The size tolerances are 0.005 for Mercury through Mars, 0.01 for Jupiter
through Neptune and 0.02 for Pluto. The eccentricity caps in that order
are 0.270, 0.065, 0.060, 0.160, 0.090, 0.120, 0.095, 0.045 and 0.280.
The Earth entry represents the Earth–Moon barycentre.

1. These bounds imply the desired radial and semimajor-axis bands. The
   radial bands separate 35 of the 36 pairs of orbiting bodies. We require
   Neptune and Pluto to remain more than 13 AU apart as a separate test.
2. [Local existence](SS9Wide/Extension.lean) and [continuation](SS9Wide/Continuation.lean)
   reduce the proof to `Control`. For every time up to the target, every
   solution from the initial state that stays in the coarse safe domain
   until that time must satisfy all 19 tests at its endpoint. The domain
   requires solar distances at least 0.27 AU, mutual distances at least
   0.12 AU and velocity components at most 20 AU/year in magnitude.
3. [`Benchmark.safe` and `million_if_controlled`](SS9Wide/Benchmark.lean)
   prove initial safety and the implication for any state in the benchmark.
   The conclusion includes existence, uniqueness, barycentre constraints
   and bounds at all real times in the interval.
4. [The derivative identities](SS9Wide/Drift.lean) cancel the central
   two-body terms in the size and eccentricity rates. A future proof needs
   to control the accumulated work and torque from the perturbing forces
   and the Neptune–Pluto encounters. Bounding each instantaneous rate in
   absolute value loses cancellations between successive orbital phases.

[Lean's axiom reports](evidence/elements-axioms.txt) list `propext`,
`Classical.choice` and `Quot.sound`. This deduction uses no numerical
trace. The [build record](evidence/phase-check.json) identifies the files.

## How demanding are the tests?

In a separate numerical survey the unperturbed orbit passed all 19 tests
at 8,041 saved dates through a million years. The smallest sampled
Neptune–Pluto distance was 16.994 AU. The Earth–Moon eccentricity reached
0.05557 against a cap of 0.060. At dates with tangent data we divided the
largest **linear** change over the benchmark box by the remaining margin
of the nominal orbit at that date. These are the maxima, grouped by test.

| Tangent data | Reciprocal size | Eccentricity squared | Neptune–Pluto distance |
|---|---:|---:|---:|
| Public 250,000-year inputs | 3.82% | 0.97% | 0.61% |
| Million-year numerical survey | 14.78% | 4.49% | 3.29% |

[The largest million-year fraction](evidence/elements.json) came from
Saturn's size at year 897,000. The table leaves room for further work.
It gives no bound on nonlinear effects across a finite box or excursions
between the samples.

A [short finite-difference experiment](tools/corners.py) took the most
sensitive normalized test at year 1,000, Neptune's reciprocal size. Its
gradient chose two opposite corners of the entire 54-dimensional benchmark.
We integrated those and the nominal point at 128 and 256 steps per year.
The two changes at the endpoint agreed with the linear prediction in
magnitude to within 0.003% at both step sizes. All three trajectories
passed the tests at integer years. [Only these corners and dates were
sampled](evidence/corners.json).

## Reproduce the checks

Work in `applications/planetary-stability/wider`. Follow the
[public Lean setup](CHECK.md#with-the-public-sources), including the
prerequisite build. To add the element proofs, run

```sh
nice -n 16 python3 -B check.py --formal ../formal --elements --output "$SCRATCH"
```

For the numerical work use Python 3.11, NumPy, mpmath, `g++` and a temporary
directory that allows loading a shared library. Set `ARCHIVE` to the
release asset [ss9-250000-inputs.tar](https://github.com/scottnarmstrong/KAM-dev/releases/tag/ss9-250000-inputs-v1)
(the tar file itself). The scripts check its digest. The last command builds
the [existing integrator](../src/scout.cpp) in temporary storage and runs six
1,000-year trajectories.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -B tests/test_diagnostics.py
python3 -B tools/pilot.py .. "$ARCHIVE"
python3 -B tools/elements.py .. "$ARCHIVE"
python3 -B tools/corners.py .. "$ARCHIVE"
```

The first two tools also accept `--fit DIRECTORY` for the separate
million-year survey. Its `t1000000.npz` and `path1000000.npz` arrays are
outside the repository. Their digests appear in the numerical records.
The public archive suffices to reproduce the 250,000-year columns and
the two-corner experiment.
