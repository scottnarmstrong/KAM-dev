# SJSU HQ · Sun, Jupiter, Saturn and Uranus

**Updated 26 Dec 2026** · [Initial precision](../applications/sjsu/precision/PRECISION.md) · [Update history](https://github.com/scottnarmstrong/KAM-dev/commits/main/docs/SJSU.md) · [Research note](explorations/sjsu-full-validated-integration.md) · [Literature review](explorations/sjsu-literature.md) · [Lean application](../applications/sjsu/validated/README.md) · [Native proofs and cluster guide](../applications/sjsu/native/README.md) · [Campaign HQ](../README.md)

**The longest reported Lean result now covers 100 million years in each direction for the full planar four-body model.** The Sun moves and all six Newtonian pairs interact. [Zohar Komargodski’s 26 December audit](explorations/sjsu-full-basis-and-curvature.md#the-proof-jobs-on-whole-nodes) reports 80,000 compiled checks and all the joins. The theorem covers the specified orbit and an extremely narrow box around it. The billion-year proof remains open.

**How narrow?** The [100-million-year result](../applications/sjsu/conditioning/results/proof_1e8.json) permits $10^{-31}$ AU per position component, about $1.50\times10^{-20}$ metres. The [million-year Lean result](../applications/sjsu/native/recorded/Through.lean.in#L41-L50) permits **0.150 nanometres** per position component. A separate external quadratic calculation reaches **0.150 millimetres** at a million years. These are sufficient conditions for confinement in a fixed mathematical model. They establish neither instability outside the boxes nor robustness to observational uncertainties. [Compare the physical widths and the new perturbation experiment](#how-much-can-the-initial-state-change).

**What has been checked?** The [million-year proof](../applications/sjsu/native/recorded/README.md) has had a separate replay of the saved terms, retaining 800 `native_decide` assumptions. The two longer [receipts](../applications/sjsu/precision/PRECISION.md#what-the-long-proofs-actually-used) match the regenerated final Lean sources and expected axiom reports. Their numerical inputs and proof files are off-repository. We have no independent replay of those two runs. A separate proof using only the three standard axioms reaches ±2,500 years.

**Progress toward one billion years.** The [proposed tables](../applications/sjsu/conditioning/results/tables_1e9.json) passed their endpoint comparisons after five correction passes. The first 40,000 of 400,000 blocks each way have a joined proof in the [100-million-year receipt](../applications/sjsu/conditioning/results/proof_1e8.json). The remaining blocks and the final assembly still require verification. The measured prefix cost projects to about [66,800 CPU-hours](#current-cluster-estimates) for all 800,000 blocks at that rate.

The [sealed five-billion-year theorem](results/SJSU.md) concerns a different system. It controls the eccentricity variables of a polynomial in which the fast orbital motions have been averaged out. Here the Sun moves and all six Newtonian pair interactions remain in the equations.

[Stability bounds](#what-stability-means-here) · [Lean proofs](#what-is-formalized-in-lean) · [Moving frames](#why-direct-integration-now-looks-plausible) · [Outlook](#outlook) · [Cluster costs](#current-cluster-estimates) · [Rust and C](#what-rust-changes-at-one-billion-years) · [Milestones](#milestones)

## The million-year run

The [one-million-year proof](../applications/sjsu/native/recorded/README.md) remains the reference for detailed replay and trust checks. The two longer proofs use different checkpoint tables and tighter starting boxes.

**100% of the two-sided interval assembled in Lean with compiler trust** · 800 of 800 blocks · **±1,000,000 years**

Each direction has 400 blocks of 2,500 years each. The two sides together comprise **8,000,000 quarter-year intervals**. Each check bounds the continuous motion within a step and the discrepancy at its end. The recorded block checks took **63.80 CPU hours** in total, excluding engine compilation, joins and retries.

| What has passed | Time from the epoch | What the result depends on |
|---|---:|---|
| [Planar example built into the repository](../applications/sjsu/validated/SJSUFull/Bridge/FullSJSU.lean#L27-L38) | ±¼ year | Lean kernel, standard axioms |
| Local planar proof using [generated integer calculations](../applications/sjsu/validated/Generate.lean) | ±2,500 years | Lean kernel, standard axioms |
| [First pair of public native proofs](../applications/sjsu/native/SJSUNative/Through2500.lean) | ±2,500 years | Standard axioms plus 2 compiled decisions |
| [Recorded Lean proof of `SJSUSchedule.Million.test 400 = true`](../applications/sjsu/native/recorded/README.md) | ±1,000,000 years | Standard axioms plus 800 compiled decisions |
| [10-million-year receipt](../applications/sjsu/conditioning/results/proof_1e7.json), physical radius $10^{-31}$ | ±10,000,000 years | Standard axioms plus 8,000 compiled decisions, reported 24 December |
| [100-million-year receipt](../applications/sjsu/conditioning/results/proof_1e8.json), physical radius $10^{-31}$ | ±100,000,000 years | Standard axioms plus 80,000 compiled decisions, reported 26 December |
| Inclined four-body example at physical radius $5\cdot10^{-22}$ | ±1,000,000 years | External arithmetic with a [conditional Lean theorem](../applications/sjsu/validated/SJSUFull/Bridge/FullSJSU.lean#L78-L90) |
| Longer planar calculation at physical radius $2\cdot10^{-24}$ | −8,025,000 to +10,000,000 years | External local checks and rational error bounds |
| [Sealed secular theorem](results/SJSU.md) | ±5,000,000,000 years | Lean kernel, standard axioms, averaged model |

**Inspect the million-year calculation.** The [recorded proof](../applications/sjsu/native/recorded/README.md) includes the [final Lean source](../applications/sjsu/native/recorded/Through.lean.in), exact input and source digests, and commands for an independent replay. The first run used an earlier block generator. Lean proved by definitional equality that the old and current decoded tables agree, and the final module is byte for byte the one produced by the public driver. Each of the nine final axiom reports lists all 800 expected decisions and the same three standard axioms.

**What is trusted.** Under [D78](DECISIONS.md#L679-L691), [native proofs](../applications/sjsu/native/README.md) live in this repository in the opt-in library `SJSUNative`. Standard axioms means `propext`, `Classical.choice` and `Quot.sound`. The kernel checks the mathematical argument and the joins. Each `native_decide` block adds one assumption about compiled evaluation, including Lean's compiler, the C compiler and runtime arithmetic. The kernel does not recompute the block's integer tests. These results are separate from the sealed count. The full four-body problem has **no sealed result**.

**Replaying the million-year proof.** Lean 4.35.0 [checked the saved proof terms](../applications/sjsu/native/kernel/README.md#the-million-year-replay) from an empty kernel environment. The nine main conclusions took about 90 seconds to replay from a separate 60 MB archive. A fresh check of the original Lean modules, including their imports and the larger correlated region, took 35 minutes 41 seconds. Both checks retain the compiler assumptions. To repeat the arithmetic, use the [800-block procedure](../applications/sjsu/native/recorded/README.md#independently-check-the-same-conclusion).

**What do the 800 assumptions say?** A [Lean program](../applications/sjsu/native/kernel/README.md#what-do-the-800-assumptions-say) checked the exact type of each assumption and the proof of its block equality. The direction, index, input table and checker all matched. The schedule uses 28 fixed-order checks, 4 with the first adaptive method and 768 with the column method. With the mathematical library already built, the kernel replayed the 4.17 MB decision segment against that build and checked four consequences for the exact orbit, the two boxes and no crossing. The [command](../applications/sjsu/native/kernel/decisions.py) with `--project` took 11.61 seconds, including compilation of the inspector. It retains all 800 assumptions.

**A kernel proof for a whole block in each direction.** Lean checked 20,000 quarter-year intervals using explicit integer polynomials and the standard axioms. The [generator and commands](../applications/sjsu/validated/README.md#reproducing-a-longer-proof-in-pieces) reproduce a small example. For a full pair use `modules 10000`. Allow several CPU hours and about 6 GB of temporary space. At this proof standard we can also start on any of 4,002 dates between 1,000 and 1,500 years on either side of the epoch and obtain 1,000 years each way at physical radius $2\cdot10^{-22}$ about the true position and velocity.

**Replacing compiled checks.** A second local assembly replaces the first block in each direction with the 2,500-year kernel proof. The two neighboring checks resume at its literal endpoints. All 796 subsequent blocks are reused. The [replacement argument](../applications/sjsu/validated/SJSUFull/Replace/Block.lean) gives the same million-year trajectory bounds with 798 compiled decisions. This is separate from the published 800-decision replay.

**Changing the starting date.** The ±1,000,000-year proof gives 6,400,002 choices of date. Choose any quarter-year on either side of the epoch between 100,000 and 900,000 years away. Start within $2\cdot10^{-22}$ per physical coordinate of the exact central orbit on that date. The same four-body bounds hold for another 100,000 years each way. The proof uses the same 800 compiled decisions.

## What stability means here

The theorem gives existence, uniqueness, bounds on the instantaneous heliocentric orbital elements, and a positive lower bound on every pairwise distance **throughout the interval**. The orbit also satisfies the barycentric Newton equations. See the [definition of the four-body conclusion](../applications/sjsu/validated/SJSUFull/Bridge/BarycentricResult.lean).

| Planet | Semimajor axis in AU | Eccentricity | Minimum distance to the Sun in AU |
|---|---:|---:|---:|
| Jupiter | 5.19–5.22 | 0.025–0.064 | 4.85784 |
| Saturn | 9.49–9.62 | 0.005–0.092 | 8.61692 |
| Uranus | 19.07–19.36 | 0.001–0.069 | 17.75417 |

These million-year bounds leave at least **3.06284 AU** between the radial ranges of Jupiter and Saturn, and **7.24913 AU** between those of Saturn and Uranus. They use velocities relative to the Sun. The [choice of velocity](explorations/sjsu-full-validated-integration.md#two-choices-of-orbital-elements) matters when comparing with the project's Kepler variables.

**The size of the initial region matters as much as the duration.** The planar calculation uses the [Table 1 data](https://arxiv.org/pdf/1010.2609#page=6) with the project's Poincaré interpretation. The inclined example starts from separate [JPL data](explorations/sjsu-full-validated-integration.md#scope-and-status). The following radii are half-widths in every indicated coordinate.

| External calculation | Radius | Duration each way |
|---|---:|---:|
| Planar, canonical coordinates | $10^{-7}$ | 1,000 years |
| Planar, physical coordinates, linear method also proved in Lean with compiler trust | $10^{-21}$ | 1,000,000 years |
| Planar, physical coordinates, quadratic method | $10^{-15}$ | 1,000,000 years |
| Spatial, physical coordinates | $5\cdot10^{-22}$ | 1,000,000 years |

Physical coordinates are positions in AU and velocities in AU/year. Canonical coordinates use the repository's scaled positions and momenta. The million-year boxes are extremely small. The results apply to the stated mathematical models. They give no guarantee for observational uncertainties, changes in the masses, other planets or relativistic corrections.

### How much can the initial state change?

[**Initial precision in physical units**](../applications/sjsu/precision/PRECISION.md) compares all the boxes. The ±1,000-year external calculation covers independent changes of **14.96 km** and **2.97 mm/s** per component (rounded). [Lean verifies this conversion](../applications/sjsu/precision/ShortBox.lean), including the correction for the Sun’s velocity. The wide trajectory calculation is external.

At a million years the linear and quadratic position half-widths differ by a factor of a million. Even rounding the exact Uranus $x$ coordinate to the nearest binary64 value in AU changes it by [about 0.165 mm](../applications/sjsu/precision/PhysicalGrid.lean). That exceeds both uniform boxes around the exact centre. The quadratic calculation separately checks a particular rounded centre.

**Why distinguish position from confinement?** In [two numerical perturbations](../applications/sjsu/precision/PRECISION.md#what-happens-if-we-perturb-by-a-kilometre-and-a-millimetre-per-second) near opposite corners of a box of 1 km and 1 mm/s per component, Jupiter ended roughly 0.7 AU from its nominal position after a million years forward. All three planets still met the orbital size and eccentricity limits at each sampled step. This experiment provides no rigorous bound on the box or between steps.

The [linear method has a proved limitation](../applications/sjsu/validated/SJSUFull/Shear/Ceiling.lean#L51-L60). Under its stated hypotheses the radius must be below $400/T^3$ for $T\ge 2000$ years. This ceiling is about 60 micrometres at a million years. A promising direction is to allow large changes in longitude and bound size and eccentricity directly. The radial ranges above would then keep every pair separated.

The [new correlated region](../applications/sjsu/native/region/README.md) contains the original $10^{-21}$ physical cube. It also contains a parallelotope with **over $10^{47}$ times that volume**. It is still extremely thin in some directions. For [one allowed displacement](../applications/sjsu/validated/SJSUFull/Directions/Width.lean), Saturn's second position coordinate moves by over $7.5\cdot10^{-15}$ AU and the other coordinates move with it.

The [determinant](../applications/sjsu/validated/SJSUFull/Directions/Determinant.lean) and [volume comparison](../applications/sjsu/validated/SJSUFull/Directions/Volume.lean) use standard Lean axioms. The [orbit proof](../applications/sjsu/validated/SJSUFull/Directions/Conclusion.lean) reuses the whole trace and checks the fit of those displacements to both starting frames. The [completed region proof](../applications/sjsu/native/region/Region1000000.lean.in) covers **±1,000,000 years** with **801 compiled decisions**. The one extra decision covers both frames. This result is separate from the quadratic calculation in the table.

## What is formalized in Lean

The [opt-in application](../applications/sjsu/validated/README.md) proves the analysis relating a finite collection of integer or rational tests to the continuous equations. The [planar calculation](../applications/sjsu/native/recorded/Through.lean.in) establishes the following closed equality.

```lean
SJSUSchedule.Million.test 400 = true
```

1. [Input](../applications/sjsu/validated/SJSUFull/Schedule/Input.lean) fixes the two numerical tables. They propose a state and a basis at each boundary. No accuracy is assumed.
2. [The equivalence `iff_blocks`](../applications/sjsu/validated/SJSUFull/Schedule/Confinement.lean#L23-L35) reduces this equality to 800 independent tests. Each checks 10,000 quarter-year intervals and the join to the next prescribed state.
3. [The orbit theorems](../applications/sjsu/validated/SJSUFull/Schedule/Confinement.lean#L36-L61) convert successful tests into confinement for the center and small initial boxes, with a no-crossing conclusion. These implications use only the standard axioms. The compiled block proofs and their joins discharge the numerical premise.
4. [The quadratic argument](../applications/sjsu/validated/SJSUFull/Quadratic/Application.lean) and [the spatial result](../applications/sjsu/validated/SJSUFull/Bridge/FullSJSU.lean#L78-L90) have their own numerical premises. A successful planar linear run does not discharge either of them.

For the proof statements and the reproduction commands, start with the [application guide](../applications/sjsu/validated/README.md). [Audit.lean](../applications/sjsu/validated/Audit.lean) lists the declarations whose axioms are inspected. Jaume's [native checking experiment on the secular model](../README.md#compiled-checks-for-the-secular-model) motivated the separation between a kernel proof of the method and faster evaluation of the arithmetic.

## Why direct integration now looks plausible

The [original plan](explorations/sjsu-full-research-plan.md) identified a problem with direct integration. Nearby planets acquire different phases. Enclosing a tilted, elongated set in a new coordinate box at every step can make the estimated error grow much faster than the true error.

Write the error as $F(t)w(t)$ and evolve the columns of $F$ with the variational equation. For exact linearized motion, **$w$ stays constant**. This lets us account separately for errors in the orbit, errors in the matrix, the mismatch at block boundaries and nonlinear terms. The calculation bounds the residuals of the approximating polynomials throughout each quarter year and checks the inverse matrix at each vertex.

Choosing the initial directions for the entire time interval is crucial. In the million-year runs the maximum absolute row sum of the frame stayed below 3.81 and that of its approximate inverse below 8.67 million. An external comparison in the ten-million-year forward calculation found that even the best diagonal rescaling of the earlier basis gives a product of the two bounds over 70 times larger than refitting the directions. See the [moving-basis derivation](explorations/sjsu-full-validated-integration.md#the-estimate-that-makes-the-calculation-possible).

## Outlook

| Target | Evidence in hand | Next test |
|---|---|---|
| **1 million years** | The planar Lean proof is complete with 800 compiled decisions. External checks also passed for a separate spatial example. | Replicate the planar run and evaluate the cost of checking more blocks using the standard axioms alone. |
| **10 million years** | [Reported complete](../applications/sjsu/conditioning/results/proof_1e7.json) at $10^{-31}$ with 8,000 compiled decisions. | Reuse the saved proof for the [conditional 108× wider box](../applications/sjsu/precision/ShortPlan.lean) and independently replay the run. |
| **100 million years** | [Reported complete](../applications/sjsu/conditioning/results/proof_1e8.json) at $10^{-31}$ with 80,000 compiled decisions. | Reuse the saved proof for the [conditional 10.8× wider box](../applications/sjsu/precision/ShortPlan.lean) and independently replay the run. |
| **1 billion years** | [Proposed tables](../applications/sjsu/conditioning/results/tables_1e9.json) for the full interval and a joined proof for its first tenth in each direction. | Complete and audit the [800,000-block proof](../applications/sjsu/validated/SJSUFull/Giga/Result.lean) at $10^{-31}$. |
| **10 billion years** | [Conditional Lean statement with integer checks](../applications/sjsu/validated/SJSUFull/TenGyr/Result.lean). Two blocks near the epoch passed. | Test whether the two starting frames keep the inverse norms and all residuals below the tighter bounds. |

### What remains to prove

**Why the radii differ.** Both longer proofs used the settings for one billion years. This makes their starting boxes much smaller than the ones in our earlier plans. [Two new Lean implications](../applications/sjsu/precision/ShortPlan.lean) keep exactly the same tests and charge for the actual number of blocks. Applied to the two original `checked` theorems, they would give physical radii $1.08\times10^{-29}$ for ten million years and $1.08\times10^{-30}$ for a hundred million. [The application step](../applications/sjsu/precision/PRECISION.md#reproduction) needs the original saved proofs.

**Separate external calculation.** At radius $2\times10^{-24}$ the [previous calculation](explorations/sjsu-full-validated-integration.md#the-ten-million-year-test) reached −8,025,000 to +10,000,000 years. Its common interval comprises 3,210 blocks per side. These are external local integer tests with rational error bounds.

[The Lean implication](../applications/sjsu/validated/SJSUFull/Ten/Result.lean) reduces the **ten-million-year** planar statement at physical radius $10^{-25}$ to 8,000 independent blocks. If those same tests pass, they also give a million years in both directions from each of 64,000,002 interior dates at radius $2.8\cdot10^{-25}$. Neither conclusion has a complete numerical proof yet.

**Earlier tests of the wider $10^{-25}$ design.** Seven of its block positions have been checked in Lean with compiler trust. The first block in each direction proves ±2,500 years with this checker. The second forward block also passed. Two more checks cover years 9,882,500–9,885,000 and 9,997,500–10,000,000 starting at the proposed checkpoints. In a [restart test](../applications/sjsu/native/checkpoints/README.md#parallel-continuation-of-a-saved-prefix) Lean also joined two newly proposed backward blocks from −8,020,000 to −8,025,000. These took 235 and 227 CPU seconds. The replacement suffix has its own ending frame. Using either late result in a proof from the epoch requires all the intervening checks with compatible checkpoints.

**The separate $10^{-28}$ target at 100 million years is open.** The [Lean implications](../applications/sjsu/validated/SJSUFull/Giga/Result.lean) use different limits on the inverse frame for the $10^{-28}$ and $10^{-31}$ designs. Passing the latter 80,000 checks does not automatically pass the former. [The billion-year proof jobs](explorations/sjsu-full-basis-and-curvature.md#the-proof-jobs-on-whole-nodes) use the $10^{-31}$ design.

**If the proposed inverse exceeds 11 billion**, a [second Lean theorem](../applications/sjsu/validated/SJSUFull/Reserve/Result.lean) allows up to **26 billion** at physical radius $10^{-32}$. The normalized error bound falls from 0.883548 to 0.861096. Both are below the limit of 0.9. Reducing the initial radius helps because the nonlinear remainder is quadratic. All residual tests and the upper bound of 6 for the frame stay in force. [A short recovery test](../applications/sjsu/native/reserve/README.md) reused the original forward proof when the backward direction needed the higher limit. This saves recomputation only if the checkpoints and all other settings stay fixed.

**How well do the billion-year coordinates work?** The moving frame converts small errors in the new coordinates to physical errors. Its inverse converts back. Write $B$ and $C$ for the largest absolute row sums of these two matrices over time, and $T$ for the target duration in years. At the simulation steps [Zohar](explorations/sjsu-full-basis-and-curvature.md#bases-fitted-with-the-checkpoint-routine) found $B<3.31$ and $C/T<7.06$ in both directions, within the linear design limits of 6 and 11. The products $BC/T$ at half-year steps were **23.24 forward and 22.15 backward**. Halving the step gave 23.23 and 22.15.

We applied the same two bases to our [saved Taylor calculations](../applications/sjsu/native/checkpoints/basis/billion/README.md#what-the-taylor-data-say) through 387 million years forward and 10 million backward. In selected intervals, the forward and backward frame peaks and the backward inverse peak agreed with Zohar’s quarter-year values to within 10 parts per million. The largest forward inverse value in his calculation occurs near year **983 million**, beyond these archives. The comparisons are numerical. They leave the continuous error bounds open.

**How much can sampling miss?** For a [100-million-year forward basis](../applications/sjsu/native/checkpoints/basis/README.md), 4,001 samples gave $BC/T=19.59$. [Checking each quarter year inside 13 selected gaps](../applications/sjsu/native/checkpoints/basis/watch/README.md) found an inverse peak 23.5% higher than the largest sampled value. Two saved matrices alone give $BC/T>25.04695$. For these matrices a common scale cannot meet the tight quadratic limits, whose product gives 24.975. Scaling the 12 columns separately brought the observed value down to **21.64**. We used seven gaps for the adjustment and six more to test it. Together these cover **0.325%** of the forward interval.

For screening, estimating the inverse with the symplectic form saved **21.2%** of the time on three of those gaps. The two inverse norm estimates agreed within 0.075% on all 13. For one billion years the remaining blocks still need validated residual checks. Even at a billion years each way, extrapolation suggests a saving of about 18 CPU-hours for one such pilot pass. The main cost is the proof.

On a longer forward pilot the corresponding products on sparse samples were 19.9 at 200 million years and 20.6 at 300 million years. At 300 million years the pilot used 15,601 sample dates to evaluate the refitted frame. A separate accuracy check compares a matrix that the exact variational flow preserves, the symplectic form, with its value at the epoch. The largest scaled discrepancy in this pilot's original frame grew from 0.00155 through 100 million years to 0.0324 through 300 million and 0.0486 through 387 million. This diagnostic gives no rigorous bound on the orbit error.

**A test beyond the fitting interval.** We held the basis fixed after fitting it on the first 300 million years of the forward pilot. At 3,480 later sample times through +387 million years, the maximum absolute row sums of the frame and inverse were 3.81 and 3.76 billion. The limits in the billion-year plan are 6 and 11 billion. The pilot sampled every 25,000 years over this later interval. It could miss larger values between samples.

At the two worst sampled dates and the ends of that interval, Lean also checked [four isolated 64-year segments](../applications/sjsu/native/bench/README.md#four-later-starting-states). Both direct and Rust-assisted calculations passed from the proposed inputs. The intervening years, the connection to the epoch and the backward trajectory remain open.

### Could we enlarge the box at one billion years?

**Yes, conditionally.** Lean has checked the [implication from a quadratic chart to the physical bounds](../applications/sjsu/validated/SJSUFull/LongQuadratic/Result.lean). Write the displacement from the center as $Fw+Z(w,w)$, where $F$ is the moving frame and $Z$ is a quadratic correction. If the second variation is accurate enough, this cancels the leading quadratic error. The main remaining term in the estimate is cubic.

| Years each way | Target physical radius | Frame limit | True inverse limit divided by years | Curvature limit | Second-variation residual |
|---|---:|---:|---:|---:|---:|
| 10 million | $10^{-17}$ | 2.5 | 10 | 0.5 | $10^{-8}$ |
| 100 million | $10^{-19}$ | 2.5 | 10 | 0.5 | $10^{-9}$ |
| 1 billion | $10^{-21}$ | 2.5 | 10 | 0.5 | $10^{-10}$ |
| 1 billion, larger norm limits | $2\cdot10^{-22}$ | 6 | 11.1 | 3 | $10^{-9}$ |

At a billion years the first option gives **ten orders of magnitude more width per coordinate** than the $10^{-31}$ linear design. It uses 92.97% of the growth allowance. The alternative retains the frame and inverse thresholds of the original linear test and uses 96.00%. See the [designs and calculator](../applications/sjsu/native/quadratic/README.md).

**How far could this go?** A [staged estimate](../applications/sjsu/native/tensor/STAGES.md) keeps the first three radii with a frame limit of 3 and curvature limit of 1. It also gives a **conditional target of $10^{-24}$ per coordinate at ten billion years**. All four use a second-variation residual of at most $10^{-10}$. Lean [carries the accumulated error](../applications/sjsu/validated/SJSUFull/Stages/Append.lean) across stage boundaries. Each stage pays for the smaller radius it needs. At ten billion years this brings the most expensive stage below 98.04% of its allowance. Charging one final radius throughout would use over 189% of that radius on the first-variation residual and block joins alone.

**What has actually passed?** The [quadratic integer checker](../applications/sjsu/validated/SJSUFull/Tensor/Scan.lean) checks the frame and chart along the **same trajectory**. It bounds residuals throughout each interval. The [longer two-sided example](../applications/sjsu/native/tensor/block/README.md) covers **±2,500 years** at radius $10^{-21}$ under the billion-year limits. Each of the [six conclusions](../applications/sjsu/native/tensor/block/Result.lean.in) has [40 compiled decisions](../applications/sjsu/native/tensor/block/assumptions.txt). Four isolated eight-year checks at proposed dates between 300 and 387 million years passed too. They have no verified connection to the epoch. A [short comparison](../applications/sjsu/native/tensor/README.md#further-checks) with initial curvature $5/8$ passed the staged one- and ten-billion-year tests over just **half a year each way**. The original tight design rejected it.

**What passed with Zohar’s inputs?** The [new trials](../applications/sjsu/native/checkpoints/basis/billion/README.md#what-lean-checked) used different starting data from the earlier ±2,500-year quadratic proof. The supplied 10-million-year and 100-million-year charts passed for **±32 years** each. For the billion-year trial we scaled both bases by $55/64$ and expressed the 100-million-year charts in these coordinates. Lean checked **±125 years** at physical radius $10^{-21}$ under the staged limits. Whether the curvature stays small enough for a billion years is unknown.

**Why fit the chart?** A change of initial chart adds a homogeneous solution $F(t)W$ to the second variation. Over the first 2,500 years the unadjusted forward peak exceeded 1,500. With a fitted chart and a rescaled frame the estimated peak fell below 0.475. The [fit and measurements](../applications/sjsu/native/tensor/README.md) help us choose the inputs. Lean checks the rounded integers independently.

**Can we split the quadratic proof across a cluster?** For the backward proof we fixed all 21 checkpoints in advance using the [parallel quadratic driver](../applications/sjsu/native/tensor/CLUSTER.md). All 20 independent checks passed. The largest proposed chart discrepancy used less than $3.45\cdot10^{-12}$ of the permitted amount. A long run still needs compatible state, frame and chart values over its whole interval.

**Cost.** The [2,500-year measurement](../applications/sjsu/native/tensor/block/README.md#cpu-cost) used 3,934 CPU seconds for both sets of proof jobs and 69 seconds for the joins. One billion years each way at that rate would use about **437,100 CPU-hours** for the proof jobs, plus **75,400** for the response maps in both directions. The estimates exclude first-order checkpoints, serial fits, proof joins, retries and audit. The lower costs in the next section cover the linear method.

### What a cluster could do

The [cluster driver](../applications/sjsu/native/README.md#prepare-a-longer-run) can generate Lean proofs and Slurm arrays for 10, 100, 1,000 and 10,000 million years. The [small test](../applications/sjsu/native/test.py) joins C-assisted and direct proofs, rejects incomplete or corrupted records and checks each assumption. We tested the array worker locally with simulated scheduling. The [sample command](../applications/sjsu/native/bench/README.md#try-selected-blocks-first) selects endpoints, intermediate blocks and optionally the neighbors of the largest recorded row sums. It reuses any successful jobs in the full plan. No full cluster run has taken place.

**The final audit can run in parallel.** In a billion-year plan with 16 children per join there are 853,339 distinct proof records. With [256 audit workers](../applications/sjsu/native/allocation/README.md#distribute-the-final-audit) the busiest worker checks 3,549 records. The final rank checks 213 upper joins and compares the digests reported for 3,126 subtrees. Those counts describe the work distribution. We have measured the proof stages on short examples only. Keep the shared files immutable throughout the audit.

**How large is a final Lean report?** We [joined 80,000 compiled comparisons](../applications/sjsu/native/bench/README.md#lean-assembly-with-many-compiled-assumptions), the decision count for the 100-million-year linear plan. The final Lean job and six assumption lists took 12.93 CPU seconds with 416 MiB peak resident memory. Checking every expected name in the 55.6 MB log took 1.46 CPU seconds. These were synthetic integer inequalities. The actual orbit modules and the 800,000-decision billion-year join still need a test at scale.

**Keeping proof terms on a cluster.** The [optional worker](../applications/sjsu/native/kernel/README.md#what-is-stored) saves enough information to reconstruct and replay a block. In one 2,500-year test at the 100-million-year settings, 188,073 extra bytes sufficed to rebuild a 783 MB private Lean file after regenerating the proposal. Lean checked it against its imports. At this rate 80,000 blocks would need about 15 GB beyond the ordinary records. Exporting them all at once could take over 62 TB of scratch space. Start with one block or a small group.

**Reuse of a verified prefix.** [The shorter-plan tool](../applications/sjsu/conditioning/shorter.py) reuses the first blocks of a longer proof at the same tolerances. It checks the block names, dates, source and file digests. The shorter plan gets its own joins and audit. This is how the first 100 million years of the billion-year plan got a separate theorem.

The [checkpoint tools](../applications/sjsu/native/checkpoints/README.md) can resume a saved prefix or prepare a new run. They fit a basis on a coarse orbit, distribute the corrections across Slurm arrays, and compare the proposed joins. Lean can flag a bad epoch, inverse or orbital reading before a full replay. Only the proof workers check all the intervening steps.

A cluster can check different blocks concurrently once the checkpoints are available. The [December 25 tables](../applications/sjsu/conditioning/results/tables_1e9.json) had no failed joins in either direction after five correction passes. The [packed output format](../applications/sjsu/conditioning/packs.py) addresses a bottleneck on the shared file system by recording a node’s completed blocks in one file.

### Current cluster estimates

**Measured on the production cluster.** The [ten-million-year receipt](../applications/sjsu/conditioning/results/proof_1e7.json) reports 602.9 CPU-hours. The [hundred-million-year receipt](../applications/sjsu/conditioning/results/proof_1e8.json) reports 6,680.6 CPU-hours, about 301 seconds per block. Both runs use the C proposal program and batched Lean arithmetic at the billion-year settings. At the second rate the full billion-year plan would cost about **66,800 CPU-hours** for proof blocks, with **60,100 CPU-hours** beyond the joined first tenth. These figures are projections from the prefix, independent of how many later blocks have already run. Add checkpoint preparation, joins, audits, retries and scheduling losses. [Full-node trials](explorations/sjsu-full-basis-and-curvature.md#the-proof-jobs-on-whole-nodes) project 65,000–71,000 core-hours on the three tested configurations.

**Earlier Rust/C timing model.** The figures below extrapolate short runs on a different configuration. They are useful for comparing implementations. The 10- and 100-million-year rows also use wider starting boxes than the two completed runs.

The [four matched trials](../applications/sjsu/native/bench/README.md#matched-trials-at-four-durations) use the Rust/C proposal generator and Lean's batched arithmetic. At every setting we checked **only 2,500 years each way** near the epoch. Identical proposals also passed the symmetric checker with the same six conclusions and assumption lists. The saving is relative to that comparison, which already includes Rust.

| Target each way | Physical radius | Blocks both ways | Saving | CPU h both ways | Wall h on 4,096 workers |
|---|---:|---:|---:|---:|---:|
| 10 million years | $10^{-25}$ | 8,000 | 23.7% | **336** | 0.12 |
| 100 million years | $10^{-28}$ | 80,000 | 26.8% | **3,687** | 1.32 |
| 1 billion years | $10^{-31}$ | 800,000 | 20.0% | **36,638** | 12.82 |
| 10 billion years | $10^{-34}$ | 8,000,000 | 7.0% | **735,666** | 256.69 |

**A faster ten-billion-year option** moves the proposal of high-precision gravitational coefficients to C/GMP. The [matched comparison](../applications/sjsu/native/refined/README.md) averaged 277.59 CPU seconds per block, down from 329.33 for a fresh run of the earlier method. The **15.7%** saving in this separate pair gives **616,860 CPU-hours** or **215 wall hours** at the same worker count and efficiency. Lean checks the supplied polynomials. Both methods proved the same physical conclusions through ±2,500 years. No ten-billion-year trajectory has been checked.

The [allocation model](../applications/sjsu/native/allocation/README.md) assumes one thread per worker at 70% of measured speed. Each worker handles up to 2, 20, 196 or 1,954 blocks. These estimates include generating polynomials and checking the proof of each block. They exclude finding and correcting the checkpoint tables, transfers, startup, queues, failed attempts, joining the proofs and auditing the result. They assume the linear test passes throughout. A cluster trial should measure the full cost of a small number of blocks before requesting a large allocation.

### Earlier timing comparisons

<details>
<summary>Show the original Lean, C/GMP and symmetric checker measurements</summary>

**Compiled Lean replay in both directions.** We compared complete 2,500-year block proofs using the standard axioms plus `native_decide`. We tested the first block in each direction for the 10-million, one-billion and ten-billion-year settings, and the first two in each direction for the 100-million-year settings. Both methods proved the same six conclusions for each short interval, with identical lists of assumptions. The [calculator and measured inputs](../applications/sjsu/native/bench/README.md) let you change the worker count, array size or speed.

| Target each way | Blocks | Lean only, CPU h | With C/GMP, CPU h | 256 cores with C | 1,024 cores with C |
|---|---:|---:|---:|---:|---:|
| 10 million years | 8,000 | 763 | 520 | 3 h | 0.74 h |
| 100 million years | 80,000 | 8,485 | 5,732 | 32.8 h | 8.2 h |
| 1 billion years | 800,000 | 81,373 | 58,019 | 13.8 d | 82.9 h |
| 10 billion years | 8,000,000 | 1,135,628 | 967,657 | 230.4 d | 57.6 d |

**What the estimates include.** The table projects the mean time per successful block onto the entire target. The two right columns assume one thread per worker, 70% of the test speed, at most 1,000 tasks per array and one active array at a time. For one direction, halve the total CPU hours. Checkpoint preparation and correction, retries, queues, transfer, the joins and final audit all cost extra. Late blocks could take longer or fail.

At Jaume's suggestion we also tried a separate C/GMP program. It proposes coefficients. [Lean checks the polynomials, residuals, inverses and joins](../applications/sjsu/validated/SJSUFull/Feed/Sound.lean). Including the time to generate the proposals, the block proofs saved **31.9%, 32.4%, 28.7% and 14.8%** respectively. On the 100-million-year settings this was 1,032 CPU seconds against 1,527 for Lean alone over four complete blocks. The [earlier comparison of 32-year stretches](explorations/sjsu-full-validated-integration.md#can-a-separate-generator-accelerate-a-lean-proof) gave smaller savings.

**Faster Lean checks at 10 million and 100 million years.** A [proof of equivalence](../applications/sjsu/validated/SJSUFull/Symmetric/Equivalence.lean) lets Lean reuse symmetric matrix entries and skip digits known to be zero. The [paired measurements](../applications/sjsu/native/bench/README.md#symmetric-interval-tests) use the first block each way. Both arms include the same C/GMP proposal algorithm. We checked identical proposal digests, endpoints, final statements and axiom lists. The original arithmetic was timed again, so compare the two columns in this table.

| Settings | Original CPU s/block | Symmetric CPU s/block | Saving in this pair | Projected symmetric CPU h both ways |
|---|---:|---:|---:|---:|
| 10 million years | 248.67 | 213.38 | 14.2% | 474 |
| 100 million years | 284.30 | 243.98 | 14.2% | 5,422 |

The [driver option](../applications/sjsu/native/README.md#faster-interval-tests) works for all four longer settings. The fixed million-year schedule uses its own checker.

</details>

### What Rust changes at one billion years

**The fastest measured combination is a Rust/C proposal followed by a Lean check that handles four coefficients at once.** The [proof of equivalence](../applications/sjsu/validated/SJSUFull/Batched/Equivalence.lean) covers acceptance and rejection. We [timed the first 2,500 years each way](../applications/sjsu/native/bench/README.md#packing-four-coefficients) at the billion-year settings, with a starting physical radius of $10^{-31}$. We kept the proposal algorithm fixed and reversed the order of the two Lean methods for the backward trial.

| Lean arithmetic with Rust/C proposals | Forward CPU s | Backward CPU s | Estimated CPU h for all 800,000 blocks |
|---|---:|---:|---:|
| Symmetric | 195.32 | 216.94 | 45,806 |
| Four coefficients at once | 164.30 | 165.44 | 36,638 |

That saves **20.0%** in the paired test. With [one derivative pass and three corrections](../applications/sjsu/native/bench/README.md#what-changes-in-checkpoint-preparation), add **11,472 CPU-hours**. The resulting **48,110 CPU-hours** correspond to roughly **17 hours on 4,096 workers** or **4.2 hours on 16,384** at 70% speed during the parallel stages. The [single-allocation driver](../applications/sjsu/native/allocation/README.md) can use that many workers. We tested the scheduling logic locally. No cluster run has taken place.

The earlier scenarios used assumed correction counts. The production proposal subsequently used five passes. The estimate leaves out the initial pilot, basis fitting, serial merges, queues, transfers, retries, proof joins and final audit. It covers the linear proof only. An earlier run of the same symmetric formulas averaged 234.32 seconds on this shared machine. Applying the same percentage saving to that run gives about 53,100 CPU-hours with the same preparation. These are two scenarios from a very small sample.

**How much of the saving comes from Rust?** The [comparison at the billion-year settings](../applications/sjsu/native/bench/README.md#one-billion-years-with-rust) uses the same symmetric formulas and checks the first 2,500 years in each direction three ways. All six final statements and their lists of assumptions matched. The two outside generators supplied identical coefficients, and neither is part of the trusted Lean checker.

| Method | Measured CPU s/block | Projected CPU h for all 800,000 blocks |
|---|---:|---:|
| Lean throughout | 320.15 | 71,145 |
| C/GMP + Lean | 233.20 | 51,823 |
| C/GMP with Rust + Lean | 234.32 | 52,071 |

[The Rust code](../applications/sjsu/native/rust/README.md) saved **25.4% of proposal time**. The total measured savings against direct Lean were **26.8%**. The difference between C and Rust was much smaller. Rust saved 5.71 CPU seconds per block in generation, then the identical Lean work took 6.83 seconds longer per block in that run. With Lean time held fixed, the change in generation alone would save **2.4%**, or roughly 1,270 CPU-hours. The raw totals were within 0.5% on this shared machine.

**Rust can also help prepare checkpoints.** Using the earlier symmetric arithmetic in a [scenario with three corrections](../applications/sjsu/native/bench/README.md#what-changes-in-checkpoint-preparation), the projected total for generating endpoints and checking the proof blocks falls from 68,331 to 62,784 CPU-hours at a common Lean speed. The endpoint timings are short samples. The actual billion-year table preparation used five passes. The initial pilot and serial merges add time.

**Earlier checkpoint estimates.** The [parallel continuation](../applications/sjsu/native/checkpoints/README.md#parallel-continuation-of-a-saved-prefix) experiment addressed 790 missing backward blocks in the separate wider ten-million-year design. The [parallel setup example](../applications/sjsu/native/bench/README.md#cost-of-preparing-checkpoints) assumes that a serial pilot and three corrections suffice. The production schedule differed.

### Ten billion years

**Ten billion years is an exploratory target.** The [new Lean checker](../applications/sjsu/validated/SJSUFull/TenGyr/Result.lean) keeps the 160-bit state and 96-bit frame grids. It increases precision for the inverse-cube forces and tightens the residual and join tests. At physical radius $10^{-34}$, the normalized error charge is at most 0.839830 against a budget of 0.9. This requires all 40 billion quarter-year tests in each direction and a proposed inverse norm of at most $10^{11}$. The [earlier bound of 0.854776](../applications/sjsu/validated/SJSUFull/Long/HighTrace.lean) concerns a different set of tolerances.

At these settings the two proofs cover **±2,500 years**. They took 458 and 413 CPU seconds with the original C-assisted method and 314 and 348 CPU seconds with Rust/C proposals and the batched checker. We know little yet about how those costs or the conditioning will change at late times. Both the mathematics and the timing refer to a fixed-mass Newtonian model.

**Why the checkpoint tolerance matters.** The 224/104-bit prototype passed 10,000 individual steps and failed its original terminal comparison. The matrix discrepancy was $5.16\cdot10^{-22}$, about 9.75 times that limit. The same trial passed a separate test that allows a larger discrepancy once every 10,000 steps. The proof must charge each such boundary.

### Arithmetic with the standard axioms only

**A kernel replay on a cluster.** For the first pair of 2,500-year blocks, input generation and kernel checking took 7.03 CPU hours in total. At this rate a million years each way would take about 2,813 CPU hours. With 800 equal jobs at 70% of the measured speed, the 256-core case needs four rounds and the 1,024-core case needs one. That gives **20 hours on 256 cores or 5 hours on 1,024 cores**, before final assembly and retries. The current generator covers the first block each way. A longer kernel proof would need to check the later bounds and joins too.

The first pair used 5.53 GB of local scratch space. Lean rebuilt the three final modules from just 2.98 MB of proof interfaces for 200 checked groups. All three public objects and the axiom lists were byte-identical to the original build. This test assumes trusted workers and transfer. An independent proof check would still have to repeat the computation.

## Milestones

- **26 Dec 2026** · [Compared the initial boxes](../applications/sjsu/precision/PRECISION.md), proved a physical inclusion for the short calculation and two conditional bounds from the saved traces, and tested two finite perturbations numerically.
- **26 Dec 2026** · [Merged Zohar’s 100-million-year receipt](https://github.com/scottnarmstrong/KAM-dev/commit/c6cda21e4112e92b9812c05071509ba1164b0179) and the [billion-year checkpoint report](../applications/sjsu/conditioning/results/tables_1e9.json).
- **24 Dec 2026** · [Ten-million-year audit](../applications/sjsu/conditioning/results/proof_1e7.json) completed with 8,000 compiled checks.

- **22 Dec 2026, 09:24 UTC** · [Merged Zohar’s experiments](https://github.com/scottnarmstrong/KAM-dev/commit/83016f03134bd8e54cbd1d20e7fcd10e9de28a04). Read the [comparison across durations](explorations/sjsu-full-conditioning-ladder.md) and [the billion-year basis and curvature study](explorations/sjsu-full-basis-and-curvature.md). The [code and data](../applications/sjsu/conditioning/README.md) include all six inputs for our [short Lean tests](../applications/sjsu/native/checkpoints/basis/billion/README.md).
- **22 Dec 2026, 09:08 UTC** · [Tested the billion-year bases](../applications/sjsu/native/checkpoints/basis/billion/README.md) in Lean for ±2,500 years with the linear method and ±125 years with a quadratic correction. Compared selected early peaks in two independent simulations.
- **22 Dec 2026, 02:35 UTC** · [Checked the types of all 800 compiled decisions](https://github.com/scottnarmstrong/KAM-dev/commit/165cf92734d015f76dee0096e6699532cb72fd19) and applied the local confinement theorems to the replayed proof.
- **22 Dec 2026, 02:06 UTC** · [Added kernel replay and an optional proof storage worker](https://github.com/scottnarmstrong/KAM-dev/commit/c6a3886e609f82f3a063cb0a0737e5f6351aff19). The saved terms passed both replay methods.
- **21 Dec 2026, 23:58 UTC** · [Published the million-year proof](../applications/sjsu/native/recorded/README.md). All nine final conclusions have exactly 800 compiler decisions. The separate correlated region has 801 and the mixed replay has 798.
- **21 Dec 2026, 23:37 UTC** · [Added prefix reuse](https://github.com/scottnarmstrong/KAM-dev/commit/1c24ad3780dc8d5009c64686b069f516406f6481) for matching checkpoint tables.
- **21 Dec 2026, 23:24 UTC** · [Measured proof assembly on synthetic comparisons](https://github.com/scottnarmstrong/KAM-dev/commit/47af1c9ff555f6d2c0b94fe869e574a14cfecdc1) at 8,000 and 80,000 compiler assumptions.
- **21 Dec 2026, 23:03 UTC** · [Added the distributed audit](https://github.com/scottnarmstrong/KAM-dev/commit/c5d613edf0aa33b71d1e47591e73ddae2a27138a). It matched serial checks of a new two-sided proof with 10 compiled decisions and two recorded trials of 2,500 years each way.
- **21 Dec 2026, 22:51 UTC** · Joined 380 blocks in each direction through ±950,000 years. All four conclusions in the generated Lean module use 760 compiled decisions. The same proof gives 6,000,002 possible starting dates for 100,000 years each way.
- **21 Dec 2026, 22:47 UTC** · [Compared 13 short pilot intervals](https://github.com/scottnarmstrong/KAM-dev/commit/4410b531a5719e757622dfe3c066d91791044873). Adjusting the 12 column lengths reduced the observed conditioning product divided by the design time from 25.05 to 21.64.
- **21 Dec 2026, 22:19 UTC** · [Added the basis importer and exact sample comparison](https://github.com/scottnarmstrong/KAM-dev/commit/4a75192ea8cc7303615ef4433fde9cf254aeb80f). A two-year test in both directions passed in Lean with four compiled decisions.
- **21 Dec 2026, 22:03 UTC** · [Added the Lean proof for externally proposed high-precision weights](https://github.com/scottnarmstrong/KAM-dev/commit/9e1560985a90a4e41b7bbd525cbe1136b2050a5d). The paired ten-billion-year tests over ±2,500 years saved 15.7% CPU time.
- **21 Dec 2026, 22:00 UTC** · Joined 360 blocks per direction. The public Lean proof generator reproduced the four conclusions through ±900,000 years with exactly 720 compiled decisions each.
- **21 Dec 2026, 21:57 UTC** · [Joined the two-sided quadratic proof through 2,500 years](https://github.com/scottnarmstrong/KAM-dev/commit/6d28c68dab21b36f11a23e91b97a196d9f95dc23). All 20 backward proof jobs accepted the chart endpoints prescribed from independent response maps.
- **21 Dec 2026, 21:25 UTC** · [Added the staged quadratic estimates](https://github.com/scottnarmstrong/KAM-dev/commit/15d9ac1d4e2698055b03787f6a7515fdd8c5ba6e) through ten billion years and tested the eight designs on short trajectories. The full numerical checks remain open.
- **21 Dec 2026, 21:11 UTC** · Joined 680 compiled decisions through ±850,000 years and checked 5,200,002 eligible starting dates.
- **21 Dec 2026, 21:05 UTC** · [Added the parallel chart fit and cluster driver](https://github.com/scottnarmstrong/KAM-dev/commit/0b2d2e639530dd20ca14361cd02af48c158818b3). The local scheduler test exercised missing inputs, corrupted checkpoints and restart.
- **21 Dec 2026, 20:48 UTC** · [Added the quadratic integer checker and two-sided proof](https://github.com/scottnarmstrong/KAM-dev/commit/1063bf9179b5867cb75431668f1d7368deab3751) through ±32 years at the tighter billion-year settings. Tested the physical conclusions of all four designs.
- **21 Dec 2026, 20:33 UTC** · Verified [matched proof timings at all four long durations](../applications/sjsu/native/bench/README.md#matched-trials-at-four-durations). The new projections for the first two targets are 336 and 3,687 CPU hours for both directions.
- **21 Dec 2026, 20:22 UTC** · Joined ±800,000 years using 640 compiled decisions. There are now 4,800,002 starting dates for intervals of ±100,000 years. The larger correlated starting region uses 641 compiled decisions.
- **21 Dec 2026, 19:48 UTC** · [Proved what a quadratic calculation would need](https://github.com/scottnarmstrong/KAM-dev/commit/3c7e5bfc9e8d58664901298f8f22e0447ee6d283) to reach larger boxes over 10 million, 100 million and one billion years. The trajectory and curvature tests remain open.
- **21 Dec 2026, 19:43 UTC** · [Proved that the batched arithmetic gives the same answer](https://github.com/scottnarmstrong/KAM-dev/commit/f85ef3386c003955a1fcf8e366fc81724b517790) and measured a 20.0% saving with Rust/C proposals at the billion-year settings.
- **21 Dec 2026, 19:41 UTC** · Joined ±750,000 years using 600 compiled decisions. The same proof allows 4,400,002 starting dates for intervals of ±100,000 years. The larger correlated starting region uses 601 compiled decisions.
- **21 Dec 2026, 19:16 UTC** · Added [parallel restart from sparse pilot data](../applications/sjsu/native/checkpoints/README.md#parallel-restart-from-sparse-pilot-data). The first two test jobs recovered the saved samples at their endpoints.
- **21 Dec 2026, 19:08 UTC** · [Proved a second inverse bound](https://github.com/scottnarmstrong/KAM-dev/commit/855e5a6e14291543a8f7266431095eff7f2e95ff) at the billion-year settings, with a way to reuse completed blocks at a smaller starting radius.
- **21 Dec 2026, 19:06 UTC** · Joined ±700,000 years using 560 compiled decisions and the larger correlated starting region using 561. [Compared Rust, C and direct Lean](../applications/sjsu/native/bench/README.md#one-billion-years-with-rust) on the first block each way at the one-billion-year settings. Added a [driver for one Slurm allocation](../applications/sjsu/native/allocation/README.md).
- **21 Dec 2026, 18:22 UTC** · Joined ±650,000 years with 520 compiler assumptions, and the larger correlated starting region with 521. [Added equivalent, faster Lean tests](https://github.com/scottnarmstrong/KAM-dev/commit/c347f502e887a72d3a8412fca899a32d0b997757) for the cluster designs.
- **21 Dec 2026, 17:41 UTC** · [Proved a larger region of correlated initial changes](https://github.com/scottnarmstrong/KAM-dev/commit/9a6066b31d9023c6c7ead86928a1e154cc53bf30). Applied the proof to ±600,000 years using 481 compiled decisions.
- **21 Dec 2026, 17:37 UTC** · [Added the ten-billion-year integer tests and a command for sampling cluster jobs](https://github.com/scottnarmstrong/KAM-dev/commit/fcc585eaea6d6702d24deba6b2bf8e161934ee1e). Verified two complete blocks at the new settings.
- **21 Dec 2026, 17:31 UTC** · Joined 480 proofs through ±600,000 years. A [parallel continuation](../applications/sjsu/native/checkpoints/README.md) of the backward proposals has passed a test on two blocks ending at −8,025,000 years.
- **21 Dec 2026, 16:39 UTC** · Compared two generation methods on eight complete blocks across three designs. Published the [inputs, timing records and CPU calculator](../applications/sjsu/native/bench/README.md).
- **21 Dec 2026, 16:00 UTC** · Reached halfway with 400 compiled decisions covering ±500,000 years. Published [the original proof record and reconstruction commands](../applications/sjsu/native/recorded/README.md).
- **21 Dec 2026, 15:16 UTC** · Joined 360 compiled decisions through ±450,000 years. Added [checkpoint preparation, correction and diagnostics](https://github.com/scottnarmstrong/KAM-dev/commit/7d251f50727d32e33815efbeabaebeeacf3cc647) for cluster runs.
- **21 Dec 2026, 14:54 UTC** · Published the [native proofs and cluster driver](../applications/sjsu/native/README.md). Joined the local Lean proof through ±425,000 years. Verified the longer external bounds through ±8,025,000 years using saved records.
- **21 Dec 2026, 14:25 UTC** · Joined 320 checks covering ±400,000 years. [Published the long-duration implications and coefficient checker](https://github.com/scottnarmstrong/KAM-dev/commit/429730c30105b3754f974ad25efa447d4bae2f28). [D78](DECISIONS.md#L679-L691) brings native proof code into this repository.
- **21 Dec 2026, 13:45 UTC** · Verified 2,500 years each way in the kernel. The longer replay reached ±350,000 years with 280 compiled decisions. Added cluster estimates and saved the longer calculations for a cluster.
- **21 Dec 2026, 12:53 UTC** · Reached 30% of the million-year replay in both directions. The new conditional Lean tests for longer durations passed their axiom checks. The 224/104-bit prototype failed a terminal comparison.
- **21 Dec 2026, 12:05 UTC** · Joined 100 blocks in each direction and checked the same 200 compiler assumptions in the consequences for other starting dates. The standard-axiom run reached ±2,000 years.
- **21 Dec 2026, 11:19 UTC** · Joined 80 blocks in each direction and checked the result against the literal inputs on `main`.
- **21 Dec 2026, 09:50 UTC** · [Published the checkpoint tables and Lean block composition](https://github.com/scottnarmstrong/KAM-dev/commit/761e36917b18621c368dc3e831d8870589c9d4ae).
- **21 Dec 2026, 03:15 UTC** · [Added the quadratic argument and Kepler bounds](https://github.com/scottnarmstrong/KAM-dev/commit/1b847f93e91ee339b9d4caa42fc7fb84086c8835).
- **20 Dec 2026** · [Proved the bridge to the equations of motion](https://github.com/scottnarmstrong/KAM-dev/commit/a9920dffaf2e006c46ef2af3f505288db31a62ab) and [published the first research note](https://github.com/scottnarmstrong/KAM-dev/commit/4d30b80c4b14ccc99c8a81bfb32f96e318344c54).
- **7 Nov 2026** · [Sealed the secular theorem](results/SJSU.md).

This page records dated milestones. The technical note gives the details of individual experiments and may describe an earlier run.
