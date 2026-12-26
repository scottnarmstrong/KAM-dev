# How much initial uncertainty does the ten-body proof allow?

**26 December 2026 · Checked implication in Lean · Application to the cluster files pending**

The same two certificate statements used in [the million-year run](https://github.com/zkomargo/KAM-dev/blob/7cf6caf6722f980b0e721102595a431e915a4a8c/docs/explorations/ss9-million-run.md)
imply a box **30,000 times wider in each of the 54 initial coordinates**.
The new half-width is $3\times10^{-28}$ AU per heliocentric position component
and $3\times10^{-28}$ AU per Julian year per velocity component. All components
may vary independently and simultaneously. The horizon is one million years forward.

[Check with the two original files](CHECK.md#with-the-production-kit) ·
[Exact statement](SS9Wide/Result.lean) ·
[Assumptions printed by Lean](evidence/implication.txt) ·
[Model and physical bounds](../README.md#the-ten-body-claim)

For a different strategy, see [testing a 1 km and 1 mm/s box](PHASE.md).
Lean proves the initial safety check and a reduction to orbital bounds.
The long-time estimates for that benchmark remain open.

## What can be claimed

The [original theorem](https://github.com/zkomargo/KAM-dev/blob/7cf6caf6722f980b0e721102595a431e915a4a8c/applications/planetary-stability/cluster/results/1000000/LongCertified.lean)
uses $10^{-32}$. It certifies a sufficient neighborhood of the specified
rational epoch. It says nothing about instability outside that box.

Here [SS9Wide.result](SS9Wide/Result.lean) takes the two path proofs
and the same match of frames and state at year 150,000. Lean checked it using
only `propext`, `Classical.choice` and `Quot.sound`.
The [cluster receipts](https://github.com/zkomargo/KAM-dev/tree/7cf6caf6722f980b0e721102595a431e915a4a8c/applications/planetary-stability/cluster/results/1000000)
give fingerprints of the two compiled proofs. Their contents are absent from
the public checkout. [LongRelaxed.lean](LongRelaxed.lean) is the final application
to be checked on the machine that retains them. It inherits the original
one million `native_decide` assumptions. This trusts the Lean and C
compilers and runtime arithmetic, including GMP.
No new annual numerical decisions are required. No replay of the cluster run
or completed wider instance is claimed here.

The conclusion is exactly [SS9L.Size.Detailed](../formal/SS9L/SizeResult.lean).
It includes existence and uniqueness, zero barycentre and total momentum,
all 45 distance bounds, and the nine instantaneous heliocentric semimajor axes
within 3% of fixed references at **every real time**. The spatial Newtonian
model, masses, epoch and units are unchanged. The Sun moves, the Earth and
Moon are one mass, and Pluto is included.

### Why this still falls short of measurement uncertainty

Using [JPL's units](https://ssd.jpl.nasa.gov/astro_par.html), the new position
half-width is $4.49\times10^{-17}$ metres. Even one metre is roughly
$2.23\times10^{16}$ times larger. The velocity half-width is about
$1.42\times10^{-24}$ metres per second. The [Horizons manual](https://ssd.jpl.nasa.gov/horizons/manual.html)
describes planetary position uncertainties on scales from metres to over
a thousand kilometres. That range gives context only. An observational
claim needs epoch-specific uncertainty information and a physical model
that accounts for errors in masses and forces as well.

## Where the gain comes from

| Checked implication | Uniform half-width | Factor over the original |
|---|---:|---:|
| [Keep the initial perturbation separate](SS9Wide/Baseline.lean) | $1.18\times10^{-29}$ | 1,180 |
| [Use both endpoints of each step](SS9Wide/Tight.lean) | $1.06\times10^{-28}$ | 10,600 |
| [Weight the errors of all 54 tangent columns](SS9Wide/Full.lean) | $3\times10^{-28}$ | 30,000 |

1. **Keep the direction of the initial error through the change of frame.**
   The internal clock runs 32 times faster, so $S$ keeps positions and divides
   velocities by 32. Let $F_0$ be the initial frame and $F_-,F_+$ the frames
   immediately before and after the change. The kernel checks a proposed
   inverse $P$ with $\lVert P F_0-I\rVert_\infty\le10^{-20}$. The original
   data already bound the error in the combined map
   $H\simeq F_+^{-1} F_- F_0^{-1}$. Exact integer checks give
   $\lVert PS\rVert_\infty\le17{,}490{,}471$ and
   $\lVert HS\rVert_\infty\le171{,}654{,}111$.
   [The entry estimate](SS9Wide/Entry.lean) pays separately for inverse
   errors, rounding at the epoch, and drift. Only the drift and initial
   rounding pay the full change-of-frame bound of 467.
2. **Interpolate between certified endpoints.** The maximum gap from a
   straight chord is at most $h^2/8$ times a bound on the second derivative.
   [Interpolation](SS9Wide/Interpolation.lean) and
   [the endpoint estimate](SS9Wide/Endpoint.lean) yield a
   [smaller nonlinear error](SS9Wide/Refined.lean) at each step.
3. **Pay for each column in proportion to its coefficient.** If the
   coefficient vector is $c$, the tangent residual costs at most
   $296\times10^{-21}\sum_j |c_j|$. For the initial image, the sum of the
   weighted row bounds is at most 50,362,116, about 5.3% of charging
   $54\times17{,}490{,}471$. [The proof](SS9Wide/ColumnRate.lean) keeps
   track of the sum and maximum separately through both legs.

[SS9Wide.Limit.uniform_ceiling](SS9Wide/Limit.lean) proves that any two
time envelopes satisfying its specific charge, column, entry and join
inequalities require $\rho\lt3.54\times10^{-28}$. This limits the benefit
of tuning the envelopes alone. It gives **no upper bound** on the
physical radius of stability.

## Other initial conditions covered by the same implication

### Independent coordinates with unequal widths

[SS9Wide.independent](SS9Wide/Independent.lean) accepts this separate
box. Multiply each entry by $10^{-30}$ in AU for position and AU per
Julian year for velocity. The six errors per body and all nine rows are
simultaneous. Some widths are smaller than in the uniform box. Taking
the larger entry of the two boxes in each coordinate is unjustified.

| Body | x | y | z | vx | vy | vz |
|---|---:|---:|---:|---:|---:|---:|
| Mercury | 100 | 100 | 100 | 214 | 100 | 366 |
| Venus | 100 | 100 | 291 | 302 | 196 | 8211 |
| Earth–Moon | 410 | 100 | 638480 | 291 | 2582 | 6087101 |
| Mars | 1056 | 100 | 4371 | 287 | 39443 | 11760 |
| Jupiter | 665 | 3019 | 34351 | 3413 | 318 | 119967 |
| Saturn | 856 | 1638 | 18197 | 271 | 212 | 15061 |
| Uranus | 3177 | 46499 | 271107 | 4994 | 249 | 72456 |
| Neptune | 11933 | 7620 | 223079 | 286 | 470 | 17829 |
| Pluto | 22045 | 252047 | 79461 | 7080 | 677 | 8850 |

[SS9Wide.shaped](SS9Wide/Gauge.lean) also accepts any physical error
$\delta$ satisfying $31\lVert PS\delta\rVert_\infty+\lVert HS\delta\rVert_\infty\le7.47\times10^{-20}$. One example is the image
$\delta=S^{-1}F_0c$ with $\lVert c\rVert_\infty\le1.5\times10^{-22}$.
The coordinates in that image are correlated.

### A large coordinated displacement

For each solution starting in the uniform box, use the state at time $\tau$,
multiply all positions by $s^2$ and divide all velocities by $s$.
[Newtonian scaling](SS9Wide/Similarity.lean) gives a new solution that reads
the original one at time $\tau+t/s^3$. For $T=10^6$, the proof permits
$s\ge1$, $s^2\le1+5.8\times10^{-12}$, $\tau\ge0$ and $\tau+T/s^3\le T$.
The [slack in the original estimates](SS9Wide/Slack.lean) keeps the
**original** distance and semimajor-axis limits valid for this entire interval.

Starting with the exact reference orbit, take $\tau=260$ seconds and
$s=1+2.8\times10^{-12}$. [SS9Wide.displaced](SS9Wide/Distance.lean)
proves that the Earth–Moon barycentre's heliocentric x coordinate changes
by **more than 7,500 km**. This is a joint change of every body. It cannot
justify an independent 7,500 km error in the Earth's position.

## Provenance

This work uses the SS9 and SS9L proof libraries of the
[ten-body project](../NOTICE.md) and Zohar Komargodski's published
[run record](https://github.com/zkomargo/KAM-dev/blob/7cf6caf6722f980b0e721102595a431e915a4a8c/applications/planetary-stability/cluster/results/1000000/record.json).
The [repository licence](../../../LICENSE) applies to the new code.
The Lean proofs, checks and documentation were prepared with AI assistance.
The text is a research note and has not been refereed. The formal statements
and the printed assumptions specify what Lean checked.
