# How precise must the SJSU initial conditions be?

**26 December 2026** · [SJSU HQ](../../../docs/SJSU.md) · [Check the claims](#reproduction)

A certificate answers a sufficient-condition question. It puts every starting
point in a specified set inside orbital bounds for the stated time. It
does **not** locate the boundary of the stable set. The longest planar
certificates use extraordinarily narrow boxes. They cannot establish
confinement for the uncertainty in a measured planetary system.

## Reading the numbers

The planar model has a moving Sun, Jupiter, Saturn and Uranus interacting
through all six Newtonian pairs. The [Table 1 centre](../validated/SJSUFull/Analysis/Table.lean#L46-L56)
uses the printed decimals with the project's Poincaré interpretation.
The masses are fixed. Each physical half-width applies independently to
**each of six heliocentric position and six velocity components**, all at once.
The conversions use [149,597,870,700 metres per AU and 31,557,600 seconds
per Julian year](https://ssd.jpl.nasa.gov/astro_par.html).

| Years each way | Position per component | Velocity per component | Basis for the claim |
|---:|---:|---:|---|
| 1,000 | 14.96 km | 2.97 mm/s | [External canonical box](../../../docs/explorations/sjsu-full-validated-integration.md#why-the-larger-cube-needs-a-second-idea), [physical inclusion proved in Lean](ShortBox.lean) |
| 1,000,000 | 0.150 nm | $4.74\times10^{-18}$ m/s | [Lean, 800 compiled checks](../native/recorded/Through.lean.in#L41-L50), physical radius $10^{-21}$ |
| 1,000,000 | 0.150 mm | $4.74\times10^{-12}$ m/s | [External quadratic validation](../../../docs/explorations/sjsu-full-validated-integration.md#following-the-curvature-for-a-million-years), physical radius $10^{-15}$ |
| 10,000,000 | $1.50\times10^{-20}$ m | $4.74\times10^{-28}$ m/s | [Lean receipt, 8,000 compiled checks](../conditioning/results/proof_1e7.json), physical radius $10^{-31}$ |
| 100,000,000 | $1.50\times10^{-20}$ m | $4.74\times10^{-28}$ m/s | [Lean receipt, 80,000 compiled checks](../conditioning/results/proof_1e8.json), physical radius $10^{-31}$ |

The displayed SI numbers are rounded. The first row is a sufficient
physical box inside a canonical box. In that row positions are unchanged
and momenta use scaled barycentric velocities. [`short_box`](ShortBox.lean)
accounts for the Sun's common velocity correction. Its precise position
half-width is **14,959.78707 metres**. Lean checks the change of variables
only. The trajectory calculation for that row used external intervals.
The table compares different methods and budgets. It cannot be used to
infer a physical rate of growth of initial errors.

The million-year [correlated region](../native/region/README.md) contains
a parallelotope over $10^{47}$ times the volume of the small cube. One
allowed displacement moves a Saturn coordinate by 1.12 mm while other
coordinates move with it. The thin directions still matter. The
quadratic calculation also covers half a unit in the last printed place
of all twelve orbital elements simultaneously. Uncertainty in real
measurements and in the equations would require separate treatment.

An example shows how small the boxes are. In AU the initial Uranus
$x$ coordinate lies between −32 and −16. In this range the spacing of
[IEEE binary64](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_math.html)
is $2^{-48}$ AU. [`grid_gap`](PhysicalGrid.lean) proves that the exact
coordinate is more than $1.1045\times10^{-15}$ AU from **every** multiple
of this spacing. Rounding just this one coordinate to the nearest double
moves it about **0.165 mm**. That is over 1.1 million times the linear
million-year half-width and slightly exceeds the quadratic half-width
around the exact centre. The quadratic calculation separately checks a
box about a [specific rounded vector](../validated/SJSUFull/Quadratic/Seeds.lean).

## What the long proofs actually used

[Zohar Komargodski's report](../../../docs/explorations/sjsu-full-basis-and-curvature.md#the-proof-jobs-on-whole-nodes)
uses the **billion-year design** for both long runs. The proof duration
comes from the number of quarter-year intervals checked. The design name
sets the tolerances. The 100-million-year result joins the first 40,000
blocks per side of the billion-year plan. The 10-million-year result
came from a separate pair of tables. The posted receipts record the
usual Lean axioms plus one `native_decide` assumption per block. The
tables, compiled proofs and actual logs are held outside this repository.
Neither long run has been independently replayed here.

One conservative choice can be removed without re-integrating an orbit.
[`ShortPlan.lean`](ShortPlan.lean) keeps the inverse limit of 11 billion
and uses the actual number of blocks when adding up the error. The two
`same` lemmas hold by definitional equality. Every trace test is unchanged.
The two `fit` lemmas prove that the smaller sums fit the scalar budget.

| Years each way | Saved trace premise | **Conditional** half-width per component (AU, AU/year) | Gain |
|---:|---|---:|---:|
| 10 million | `Both (long Giga.billion) 40000000` | $1.08\times10^{-29}$ | 108× |
| 100 million | `Both (long Giga.billion) 400000000` | $1.08\times10^{-30}$ | 10.8× |

The two `wider` theorems use only `propext`, `Classical.choice` and
`Quot.sound`. The missing arguments are the original `checked` theorems.
Applying them will retain the original compiled assumptions. Even the
larger conditional widths remain far below observational scales. The
separate $10^{-25}$ and $10^{-28}$ plans in [the application](../validated/README.md)
ask for stronger trace bounds.

## What happens if we perturb by a kilometre and a millimetre per second?

We tried a numerical stress test at those per-component scales.
The [experiment](corners.py) uses the binary64
[ABA(8,6,4) splitting](../conditioning/sjsu_tangent.cpp) on the planar
model. We propagated the derivative of the discrete map at the centre.
The signs of the 12 initial perturbations maximize the **linearized**
change of a planet's heliocentric longitude at year 1,000,000. Jupiter
gave the largest response. We then integrated both opposite corners up to binary64 rounding,
keeping the signs fixed when halving the time step.

| Change at year 1,000,000 from the nominal orbit | First corner | Opposite corner |
|---|---:|---:|
| Jupiter longitude | +7.73° | −7.92° |
| Jupiter position, Euclidean distance | 0.701 AU | 0.715 AU |
| Saturn position, Euclidean distance | 0.934 AU | 1.013 AU |
| Uranus position, Euclidean distance | 0.712 AU | 0.715 AU |

These are the quarter-year results, forward only. All three trajectories
at both step sizes stayed inside the [million-year semimajor-axis and
eccentricity bands](../../../docs/SJSU.md#what-stability-means-here)
at every step endpoint. The smallest sampled Jupiter–Saturn distance
was 3.679 AU. Across the three trajectories, halving the step from half
a year to a quarter changed the positions by at most 589 km at common
100-year dates. This is a comparison of two discretizations, with no
rigorous truncation or rounding error bound. See the [full numbers and
corner signs](corners.json).

The experiment illustrates the difference between predicting a planet's
location and bounding the size and shape of its orbit. It samples two
perturbations out of a twelve-dimensional box. It proves nothing for the
intervening points or times.

## What could improve the picture?

Under its stated bounds on the orbit, frames and residuals, the
[linear-chain obstruction](../validated/SJSUFull/Shear/Ceiling.lean#L51-L60)
requires $\rho < 400/T^3$ for $T\ge 2000$ years. At a million years this
gives a ceiling of about **60 micrometres** per position component for
that proof method. The external quadratic result already exceeds it.

A useful next target is to fix a physical box **before** choosing the
horizon. The 1 km / 1 mm/s benchmark fits the short calculation. To
extend the time, control orbital size and eccentricity directly, keep
track of the phases that affect the forces, and allow large errors in
absolute longitude. There is a simplification here compared with
[the ten-body problem](../../planetary-stability/wider/PHASE.md).
For the three planets the desired radial bands are disjoint, so the
orbital-element bounds alone separate all the pairs. The hard step is
to bound the accumulated perturbations uniformly over all initial
conditions and times.

## Reproduction

From `applications/sjsu/precision`, run `python3 -IB check.py`. It checks
the two receipt digests and the record counts, reconstructs the final Lean
sources and expected six assumption reports, and matches their hashes.
This checks consistency only. With NumPy installed, `python3 -B test.py`
also checks units, corner selection and the recorded numerical ranges.
It verifies that a mismatched compiled file is rejected.

For the Lean checks use the [validated application's build](../validated/README.md#build-and-audit)
with Lean 4.35.0. From `applications/sjsu/validated` run

```sh
nice -n 16 lake env python3 -IB ../precision/check.py --lean
```

This compiles all three local proofs and imports the two implications
afresh. It uses one Lean thread. On a machine with the *original* matching
final `proof.olean`, set `ROOT` to its path and `OUT` to a new directory
outside the repository. From the same working directory run

```sh
nice -n 16 lake env python3 -IB ../precision/check.py --apply 8 --root "$ROOT" --out "$OUT"
```

Use `7` with the 10-million-year file. [The driver](check.py) checks the
file digest before import and compares the new theorem's assumption list
with every expected block name. This mode awaits the actual proof files.
It applies a saved proof, without repeating the original arithmetic or
auditing all its inputs.

For the floating-point experiment use Python 3.11, NumPy, mpmath and a
C++17 compiler. From `applications/sjsu/precision` run

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
nice -n 16 python3 -B corners.py --years 1000
nice -n 16 python3 -B corners.py --years 1000000
```

The second command took about 65 CPU seconds on one core. The first is a
short smoke test and selects its own corner. Compiler and platform
differences can change the last digits of these numerical results.
