# Validated integration of the Sun, Jupiter, Saturn and Uranus

**Lean has proved confinement through ±1,000,000 years for the full planar Newtonian four-body system.** The [completed certificate](../native/recorded/README.md) covers the specified orbit and a physical box of half-width $10^{-21}$ per initial position and velocity coordinate, at fixed masses.

This library proves the mathematical implications from local arithmetic tests to continuous motion using only the standard axioms. The [native library](../native/README.md) proves `SJSUSchedule.Million.test 400 = true` with 800 `native_decide` computations. Together they give the [planar four-body conclusions](../native/recorded/Through.lean.in#L41-L50). The spatial and longer calculations still have outstanding numerical premises in Lean.

See [SJSU HQ](../../../docs/SJSU.md) and [the recorded native proof](../native/recorded/README.md) for the duration reached under each trust convention. Start with [the research note](../../../docs/explorations/sjsu-full-validated-integration.md) for the numerical experiments. Read [FullSJSU.lean](SJSUFull/Bridge/FullSJSU.lean) for the exact statements and [BarycentricResult.lean](SJSUFull/Bridge/BarycentricResult.lean) for the meaning of `FourBody`. This package imports a small part of the KAM library. It is separate from the [sealed theorem for the secular polynomial](../../../docs/results/SJSU.md).

## Results

The table lists the statements in `SJSUAnalysis` and the premises of each particular proof. The completed [million-year calculation](#the-arithmetic-for-a-specific-pair-of-million-year-paths) uses the separate block test in `SJSUSchedule.Million`. A physical box bounds each component of the Sun-relative positions in AU and velocities in AU/year. A canonical box uses the project's scaled positions and momenta. The masses are fixed.

| Declaration | Years | Starting set | Numerical hypothesis of this declaration |
|---|---:|---|---|
| `PlanarBridge.shortExact` | ±¼ | Exact planar center | None |
| `PlanarBridge.shortPhysical` | ±¼ | Physical radius $10^{-22}$ | None |
| `PlanarBridge.shortBox` | ±¼ | Canonical radius $6\cdot10^{-25}$ | None |
| `PlanarBridge.fullMillion` | ±1,000,000 | Physical radius $10^{-21}$ | `SJSUPacked.FullTest` |
| `PlanarBridge.fullMillionBox` | ±1,000,000 | Canonical radius $7\cdot10^{-24}$ | `SJSUPacked.FullTest` |
| `PlanarBridge.fullMillionRational` | ±1,000,000 | Physical radius $10^{-21}$ | `SJSURational.Planar.Test` |
| `SpatialBridge.fullMillion` | ±1,000,000 | Physical radius $5\cdot10^{-22}$ | `SJSURational.Spatial.Test` |
| `PlanarBridge.fullTenMillion` | 0 to 10,000,000 | Physical radius $10^{-25}$ | `SJSURational.Ten.Test` |
| `PlanarBridge.fullBillion` | 0 to 1,000,000,000 | Physical radius $10^{-31}$ | `SJSURational.Billion.Test` |

The much wider $10^{-7}$ canonical cube for 1,000 years each way uses a different, external argument. This package makes no Lean claim at that radius.

For `FourBody` the conclusions include the moving-Sun equations with uniqueness, the reconstructed barycentric Newton equations, osculating element bounds and six lower bounds on mutual distances. The time intervals are closed. For the short and million-year theorems the common outer bounds are

| Planet | Semimajor axis (AU) | Eccentricity | Minimum distance to the Sun (AU) |
|---|---|---|---:|
| Jupiter | [5.19, 5.22] | [0.025, 0.064] | 4.85784 |
| Saturn | [9.49, 9.62] | [0.005, 0.092] | 8.61692 |
| Uranus | [19.07, 19.36] | [0.001, 0.069] | 17.75417 |

The adjacent annuli are separated by at least 3.06284 and 7.24913 AU. The two forward-only implications in this table use [wider bounds](SJSUFull/Rational/RationalTargets.lean). These results concern specified mathematical models. They make no claim of observational accuracy or stability for all time.

## Proof outline

* **Transport.** Write the initial error on each step in a basis transported by the variational equation. [Step](SJSUFull/Analysis/Step.lean) gives local existence. [Transport](SJSUFull/Analysis/Transport.lean) subtracts the transported variation before bounding the nonlinear remainder. [Join](SJSUFull/Analysis/Join.lean) accounts for endpoint discrepancies and the inverse of the next frame. The old radius has coefficient one in the resulting recurrence. [Chain](SJSUFull/Analysis/Chain.lean) connects successive solutions.
* **Initial conditions.** [Table](SJSUFull/Analysis/Table.lean) defines the planar center through Kepler's equation. [InitialValues](SJSUFull/Analysis/InitialValues.lean) checks its conversion to two fixed grids. [Conversion](SJSUFull/Analysis/Conversion.lean) treats the canonical cube. [SpatialData](SJSUFull/Analysis/SpatialData.lean) specifies a separate inclined example. [Models](SJSUFull/Analysis/Models.lean) fixes the masses and the factor `l` from years to project time units.
* **Concrete local tests.** [PackedRecords](SJSUFull/Polynomial/PackedRecords.lean) gives the integer premise. It requires a trace in each direction, including tests at every vertex, on every quarter-year polynomial and at the joins. The tests allow a choice between coefficient bounds and weighted sums. [RationalTrace](SJSUFull/Rational/RationalTrace.lean) gives another interface for arbitrary finite polynomial degrees. Both express conditions on numerical data. Neither assumes the existence or the stability of an exact trajectory.
* **Closed examples.** The coefficients are literals. [EpochStep](SJSUFull/Polynomial/EpochStep.lean) and [PreviousStep](SJSUFull/Polynomial/PreviousStep.lean) check the first two steps from time zero. [RevisitTest](SJSUFull/Polynomial/RevisitTest.lean) gives an additional isolated step for which a coefficient test fails and the weighted test succeeds. This isolated step does not supply a trajectory from time zero to that point.
* **Long intervals.** [PlanarSummary](SJSUFull/Arithmetic/PlanarSummary.lean) and [SpatialSummary](SJSUFull/Arithmetic/SpatialSummary.lean) check 400 block records in each direction. The summaries give the comparison constants and the outer bounds for the observations. They cannot establish the provenance of the records. [ContinuousBands](SJSUFull/Analysis/ContinuousBands.lean) passes from vertex estimates to all times. [RationalLong](SJSUFull/Rational/RationalLong.lean) instead uses uniform requirements for the two longer horizons.

## Longer intervals in both directions

The following planar results use the exact same initial point as `PlanarBridge.shortExact`. Each row still requires the indicated arithmetic tests at every vertex, step and join. The first three use uniform estimates. All radii are simultaneous absolute bounds in each position and velocity at fixed masses.

| Declaration | Years each way | Physical radius | Hypothesis |
|---|---:|---:|---|
| `SJSULong.ten` | 10,000,000 | $10^{-25}$ | `SJSULong.TenTest` |
| `SJSULong.billion` | 1,000,000,000 | $10^{-31}$ | `SJSULong.BillionTest` |
| `SJSULong.Shooting.uniform` | 1,000,000,000 | $10^{-31}$ | `SJSULong.Shooting.Uniform` |
| `SJSULong.Shooting.sparse` | 1,000,000,000 | $10^{-31}$ | `SJSULong.Shooting.Sparse` |
| `SJSUScaled.billion` | 1,000,000,000 | $10^{-31}$ | `SJSUScaled.Complete` |
| `SJSULong.TenBillion.uniform` | 10,000,000,000 | $10^{-34}$ | `SJSULong.TenBillion.Uniform` |
| `SJSULong.TenBillion.Pieces.sparse` | 10,000,000,000 | $10^{-34}$ | `SJSULong.TenBillion.Pieces.Sparse` |

[Design](SJSUFull/Long/Design.lean) treats the first two comparisons. [Majorants](SJSUFull/Long/Majorants.lean) checks rational sums for the proposed residual bounds. [Shooting](SJSUFull/Long/Shooting.lean) and [Match](SJSUFull/Long/Match.lean) allow separately computed segments. The sparse variant permits a larger error at the end of each 2,500-year block. [Sparse](SJSUFull/Long/Sparse.lean) counts those charges in the scalar estimate. All four use the wider long-time bands. **No billion-year trajectory has been checked.**

[Choices](SJSUFull/Scaled/Choices.lean) permits a shorter polynomial in the variable $t/2$ on any subset of the quarter-year steps. [Substitute](SJSUFull/Scaled/Substitute.lean), [Edges](SJSUFull/Scaled/Edges.lean), [Path](SJSUFull/Scaled/Path.lean) and [Joins](SJSUFull/Scaled/Joins.lean) convert the exact rational tests back to physical time, including the factor of one half on the velocity rows. The kernel checks the numerical majorants in [Bounds](SJSUFull/Scaled/Bounds.lean). Neither the choice of a shorter step polynomial nor a return to the original procedure excuses any local test.

[TenBillion](SJSUFull/Long/TenBillion.lean) reuses the billion-year rational tests on a finer grid than the 160/96-bit Boolean. It retains the sharper state and variation defect bounds $5.22\cdot10^{-46}$ and $7.67\cdot10^{-23}$. The uniform comparison tests the proposed inverse against $1.1\cdot10^{11}$, uses the true inverse bound $1.11\cdot10^{11}$ and has join parameters $2^{-164}$ and $2^{-89}$. [HighCharges](SJSUFull/Long/HighCharges.lean) and [HighTrace](SJSUFull/Long/HighTrace.lean) allow larger jumps at block ends and test the proposed inverse against $10^{11}$. This gives a true inverse bound of $1.01\cdot10^{11}$. The join parameters are $2^{-224}$ and $2^{-104}$ in the interior, $2^{-144}$ and $2^{-69}$ at block ends. This second estimate costs at most 0.854776 of the initial frame radius, against 0.9 allowed. **Both ten-billion-year tests are conditional** on all 40 billion quarter years per direction. Each uses the wider [long-duration bands](SJSUFull/Rational/RationalTargets.lean).

A separate rational estimate uses [200 pairs of forward bounds](SJSUFull/Long/Forward.lean) at ten million years. The kernel checks the weights and scalar inequality at physical radius $2\cdot10^{-24}$. Each pair covers twenty consecutive blocks of 10,000 quarter years. [Records](SJSUFull/Long/Records.lean) specifies what must hold about both traces, including the [stricter observation limits](SJSUFull/Long/Observed.lean). [The conclusion](SJSUFull/Long/Conclusion.lean) gives the same outer bands as at one million years if both comparisons and both traces pass. The backward data are incomplete. The canonical half-width is the physical radius divided by 139 about the **exact** canonical preimage. Rounding the center to the earlier 26-place anchor would need a further estimate at that radius.

## A Boolean for ten million years

[SJSUReplay.Ten.test](SJSUFull/Ten/Run.lean) takes two sequences of checkpoints and the number of blocks each way. For the full length, the numerical premise is

```lean
SJSUReplay.Ten.test x y 4000 = true
```

Each sequence has type `Nat → SJSUTaylor.Tick`. Only indices 0 through 4000 are used. Each checkpoint proposes 12 entries for the state and 144 for the frame. The forward and backward frames may differ. The epoch position is fixed and the backward run reverses the velocities. The repository includes four blocks as runnable examples. The full 8,000 blocks remain a numerical premise.

[Proposal](SJSUFull/Ten/Proposal.lean) constructs polynomials of degree at most 80 for position and 48 for its first variation. A rejected candidate can be tried again with more terms. [Interval](SJSUFull/Ten/Interval.lean) checks every coefficient of the residual polynomials, including the products of highest degree. [IntervalProof](SJSUFull/Ten/IntervalProof.lean) and [NodeProof](SJSUFull/Ten/NodeProof.lean) transfer the integer tests to the continuous estimates.

[Cover](SJSUFull/Ten/Cover.lean) proves the equivalence `test_iff` with independent block tests, and [Grouping](SJSUFull/Ten/Grouping.lean) concatenates groups with matching boundary values. [Charges](SJSUFull/Ten/Charges.lean) accounts for 4,000 larger endpoint tolerances per direction. The [orbit conclusions](SJSUFull/Ten/Result.lean) give the same outer bands as at a million years, with physical radius $10^{-25}$. This calculation uses uniform frame bounds. The preceding rational comparison permits a larger radius if both its weighted estimates and all trajectory tests pass.

### Trying a few steps

[Examples](SJSUFull/Ten/Examples.lean) supplies the eight proposed checkpoints for the first block each way and forward blocks 3953 and 3999. [First](SJSUFull/Ten/First.lean) gives an explicit ±2,500-year consequence of proving both epoch checks. [RunTen](RunTen.lean) prints a diagnostic. In the application directory, after the build, try one step at each of these starting points.

```sh
lake env lean -j1 --run RunTen.lean sample forward 0 1
lake env lean -j1 --run RunTen.lean sample backward 0 1
lake env lean -j1 --run RunTen.lean sample forward 3953 1
lake env lean -j1 --run RunTen.lean sample forward 3999 1
```

A sample stops early. For a full block including its terminal check, replace `sample forward 3953 1` with `block forward 3953`. This evaluates 10,000 intervals and can take a long time in the interpreter. Successful late blocks test only the proposed local data. The orbit from the epoch still needs all preceding blocks.

## Integer tests for longer durations

The [two plans](SJSUFull/Giga/Plans.lean) use the same proposed integer state and frame format as `Ten.test`. The physical radius is a half-width in each position and velocity coordinate. The duration is in years from the epoch, in each direction.

| Numerical premise in `SJSUReplay.Giga` | Total blocks | Physical radius | Duration |
|---|---:|---:|---:|
| `test hundred x y 40000 = true` | 80,000 | $10^{-28}$ | ±100,000,000 |
| `test billion x y 400000 = true` | 800,000 | $10^{-31}$ | ±1,000,000,000 |

Both premises are open. Under these assumptions [Result](SJSUFull/Giga/Result.lean) gives four-body confinement, bounds for the Kepler elements of the exact input and radial separation. The [test](SJSUFull/Giga/Run.lean) includes the first and last vertices. [Cover](SJSUFull/Giga/Cover.lean) proves `test_iff` and [Grouping](SJSUFull/Giga/Grouping.lean) proves how to join batches.

[Interval](SJSUFull/Giga/Interval.lean) and [IntervalProof](SJSUFull/Giga/IntervalProof.lean) use the same maximum degrees as for ten million years, with stricter residual tolerances. The extra endpoint allowances are $2^{-130}$ per state coordinate and $2^{-62}$ per frame entry. [Charges](SJSUFull/Giga/Charges.lean) accounts for how often these apply. [Design](SJSUFull/Giga/Design.lean) checks both total error budgets in Lean. Generating the needed compatible checkpoint tables remains a separate task.

### A second inverse limit for one billion years

The [revised comparison](SJSUFull/Reserve/Design.lean) reduces the normalized charge for the original billion-year plan from at most 0.897151 to at most **0.883548**. The allowed total is 0.9. Only the analytical upper bound on the true inverse and the starting radius in the moving frame change. The original physical radius $10^{-31}$ and all the integer tests remain the same.

An alternative [plan](SJSUFull/Reserve/Plan.lean) allows a proposed inverse norm of **26 billion** in place of 11 billion and uses a physical half-width $10^{-32}$. The normalized charge is at most 0.861096. [The proof of relaxation](SJSUFull/Reserve/Relax.lean) applies to any segment at its original endpoints and indices. The [four-body conclusion](SJSUFull/Reserve/Result.lean) still requires `Both (long Giga.reserve) 4000000000`. A smaller starting box does not fix a failed polynomial, frame, orbit or jump test. See the [native guide](../native/reserve/README.md) for a short example with both kinds of segment.

## Quadratic charts over long intervals

[Four conditional results](SJSUFull/LongQuadratic/Result.lean) use the same planar model, fixed masses, initial center and orbital bands. Each requires two [first-order paths and their second variations](SJSUFull/LongQuadratic/Evidence.lean). The second variation must use the very same state and frame data. Its differential residual is bounded uniformly within each step. The [growth estimate](SJSUFull/LongQuadratic/Charges.lean) charges larger first-order join errors once per 10,000 steps. The [orbital proof](SJSUFull/LongQuadratic/Orbit.lean) uses the stricter observation windows of the long calculation.

The [proved scalar comparisons](SJSUFull/LongQuadratic/Cases.lean) allow physical radii of $10^{-17}$, $10^{-19}$ and $10^{-21}$ at ten million, one hundred million and one billion years each way respectively. The fourth design retains the original billion-year inverse and frame limits at radius $2\cdot10^{-22}$. These results require additional curvature and residual checks. **The numerical hypotheses remain open for all four designs.** See the [limits and sensitivity calculation](../native/quadratic/README.md).

The [staged bounds](SJSUFull/Stages/Result.lean) allow frame norms up to 3 and curvature up to 1 at the first three radii. They also give a conditional target of $10^{-24}$ at ten billion years each way. [Joining the stages](SJSUFull/Stages/Append.lean) carries all accumulated error forward. The same integer test is used throughout. See the [schedules and calculator](../native/tensor/STAGES.md).

The [quadratic integer checker](SJSUFull/Tensor/Scan.lean) reads two streams in lockstep. It verifies the first variation and all mixed columns of the quadratic correction, with full-interval residual bounds. [Soundness](SJSUFull/Tensor/Sound.lean) produces a segment, [composition](SJSUFull/Tensor/Path.lean) uses matching endpoints and [the final implications](SJSUFull/Tensor/Result.lean) give the physical region for the number of quarters covered in both directions. The [short example](../native/tensor/README.md) checks 128 quarters each way. A [longer proof](../native/tensor/block/README.md) checks 10,000 quarters each way with the tight billion-year bounds, including twenty backward segments with prescribed chart endpoints.

## Integer checks for ten billion years

The new [ten-billion-year theorem](SJSUFull/TenGyr/Result.lean) is conditional. In Lean the premise is

```lean
SJSUFeed.Both SJSUFeed.tenGyr 40000000000
```

It requires two checked paths of 40 billion quarter years, starting at the same epoch with the appropriate velocity signs. The conclusion covers **every real time** in the interval. The physical radius is $10^{-34}$ per component about `PlanarModel.center`. `tenBillionExact` treats that exact center, `tenBillionCanonical` gives the canonical radius $10^{-34}/139$ about its exact preimage `fromPhysical l ν c PlanarModel.center`, and `tenBillionSeparated` gives no crossing throughout the interval. The same [implication for shorter paths](SJSUFull/TenGyr/Result.lean) uses only the length actually checked.

* [Rules](SJSUFull/TenGyr/Rules.lean) retains the checkpoint grids of 160 fractional bits for the state and 96 for the frame. It recomputes all 161 coefficients of each proposed squared distance from the position polynomial. It then proposes the inverse-cube factors with 192 fractional bits.
* [Interval](SJSUFull/TenGyr/Interval.lean) checks the recomputed values, the Newtonian equations and all 12 columns of the variational equation. [Tolerance](SJSUFull/TenGyr/Tolerance.lean) bounds the two defects by $2.4\cdot10^{-46}$ and $6.5\cdot10^{-23}$. An inaccurate proposal can make a step fail.
* [NodeProof](SJSUFull/TenGyr/NodeProof.lean) converts tested row sums and inverse residuals into the frame and inverse bounds 6 and $1.01\cdot10^{11}$. The proposed inverse must have norm at most $10^{11}$. [Boundary](SJSUFull/TenGyr/Boundary.lean) permits extra discrepancies of $2^{-141}$ per state coordinate and $2^{-67}$ per frame entry once every 10,000 steps.
* [Charges](SJSUFull/TenGyr/Charges.lean) accounts for every such restart. Lean proves an upper bound of **0.839830** for the total normalized error charge against a budget of **0.9**. This verifies the scalar comparison alone. It leaves 8,000,000 complete block checks to establish the long premise.

This version and the rational calculation on the finer grid above use different local error tests. The [cluster driver](../native/README.md#prepare-a-longer-run) selects the integer version with `--million-years 10000`.

An optional [reader](SJSUFull/Refined/Reader.lean) accepts high-precision weight proposals from C/GMP. The [soundness proof](SJSUFull/Refined/Result.lean) reconstructs the original interval condition for the supplied polynomials. It reaches the same physical conclusion with the same radius. See [measurements and replay commands](../native/refined/README.md). The implication uses standard axioms. Each numerical block uses `native_decide`.

## Checking supplied coefficients on a cluster

[RunSpan.lean](RunSpan.lean) can try all four longer tests on a short sample. From this application directory after the build, try

```sh
lake env lean -j1 --run RunSpan.lean 10 backward 0 example sample 1
lake env lean -j1 --run RunSpan.lean 100 forward 0 example sample 1
lake env lean -j1 --run RunSpan.lean 1000 forward 0 example sample 2
lake env lean -j1 --run RunSpan.lean 10000 forward 0 example sample 1
```

The first argument selects a duration in millions of years. The second selects a direction. The third is a zero-based block index. The examples reuse the previous four pairs of starting and ending vertices. A sample tests its starting vertex and the requested number of steps. It omits the terminal comparison. A complete block can take a long time in the interpreter.

To use your own data replace `example` by a path. Put the two checkpoints on separate lines, with 156 signed decimal integers separated by single spaces on each line. First come six positions and six velocities in planet order with two components per planet, then the 144 entries of the frame in row-major order. Scale by $2^{160}$ for state and $2^{96}$ for frame. For backward time negate the velocity coordinates and the six corresponding rows of the physical frame. Use `block` in place of `sample 1` to check all 10,000 steps by internal generation and compare against the supplied endpoint.

With `hints OFFSET N FILE` the two checkpoints refer to a span of `N` quarter years beginning `OFFSET` steps into the block. The span must fit within that block. The [decoder](SJSUFull/Feed/Read.lean) reads proposed polynomials and endpoints. The [checker](SJSUFull/Feed/Scan.lean) tests each actual value. It requires the exact endpoint unless the interval ends at a multiple of 10,000 steps. There it can charge a bounded discrepancy. The file is data only. No generator code is loaded into Lean.

The [soundness proof](SJSUFull/Feed/Sound.lean) turns a successful Boolean check into a path between the given vertices. [Direct](SJSUFull/Feed/Direct.lean) does the same for an internally generated block. [Join](SJSUFull/Feed/Join.lean) composes adjacent proofs with matching indices, states and matrices. The two paths must start at the epoch with opposite time directions. [Result](SJSUFull/Feed/Result.lean) gives the physical and canonical bounds, Kepler elements and separation. [Window](SJSUFull/Feed/Window.lean) gives the same family of interior start dates as for internal generation.

A successful command-line diagnostic is **not a proof**. A compiler-assisted proof of a Boolean uses extra trust in compiled evaluation. The application contains the implications with only the standard axioms. The [project policy](../../../docs/DECISIONS.md#L679-L691) governs separate compiled proofs.

## Changing the starting date

[Family](SJSUFull/Shift/Family.lean) uses one exact central orbit for all new starting dates. At each date take **every** initial state within the specified physical radius of the central orbit on that date. Existence, uniqueness and the original element and separation bounds hold for the indicated time in both directions. The times are quarter-year multiples. Each absolute date range includes both endpoints and both signs.

| Implication | Years from original epoch | Number of starting dates | Years each way from each date | Physical radius |
|---|---:|---:|---:|---:|
| [Planar block test](SJSUFull/Shift/Schedule.lean) | 100,000–900,000 | 6,400,002 | 100,000 | $2\cdot10^{-22}$ |
| [Spatial rational test](SJSUFull/Shift/Spatial.lean) | 100,000–900,000 | 6,400,002 | 100,000 | $10^{-22}$ |
| [Planar ten-million-year rational test](SJSUFull/Shift/Family.lean) | 1,000,000–9,000,000 | 64,000,002 | 1,000,000 | $2\cdot10^{-25}$ |
| [Planar ten-million-year integer test](SJSUFull/Ten/Restarts.lean) | 1,000,000–9,000,000 | 64,000,002 | 1,000,000 | $2.8\cdot10^{-25}$ |

These statements require successful tests for the original orbit. The rational ten-million-year theorem also uses both scalar comparisons. This package includes `SJSULong.Observed.Forward.checked` for the forward estimate. The radius is relative to the true position and velocity. Any discrepancy with printed data must be accounted for separately.

[Reverse](SJSUFull/Shift/Reverse.lean) reflects the velocity rows and runs each polynomial backward from its own endpoint. [Near](SJSUFull/Shift/Near.lean) transfers the inverse bound across the difference from the stored vertex. [Count](SJSUFull/Shift/Count.lean) handles extra block charges even if the new epoch falls between checkpoints. [The comparison](SJSUFull/Shift/Estimate.lean) uses the smaller error of the central orbit before adding the new perturbation.

## Comparing initial bases

[SJSUBasis](SJSUFull/Basis/Control.lean) asks how small the product of two bounds can be for an exact solution of the variational equation, in the chosen physical units. Take the supremum of the frame norm and the supremum of its inverse norm separately. Use the same initial basis throughout one time direction.

[Check](SJSUFull/Basis/Check.lean) tests a signed integer direction at one stored matrix and a row of another matrix. The five basis `passes` declarations verify the arithmetic with `decide +kernel`. [Route](SJSUFull/Basis/Route.lean) bounds composition of a sequence of maps close to the identity, in either direction. [Interpolate](SJSUFull/Basis/Interpolate.lean) gives a continuous bound from grid samples and a second derivative estimate.

On the forward ten-million-year example, [TenForward](SJSUFull/Basis/TenForward.lean) gives a lower bound of 156,589,297 on the product for any transported basis under the transport hypotheses. [SJSUBasis.TenForward.all_bases](SJSUFull/Basis/Quality.lean) compares that lower bound with an upper bound for the fitted basis. It gives a factor strictly below 1.319. To apply it one still needs `Between` for the true derivative from year 150,000 to year 9,882,500 and the two `Profile` hypotheses for signed evaluations of the exact fitted frame and its inverse. These include the grid, curvature and supremum conditions. The finite row test alone gives no orbit bound.

[Diagonal](SJSUFull/Basis/Diagonal.lean) treats the initial matrix used at one million years. Given bounds on the sixth row of the old transported frame and on all inverse row sums at year 9,882,500, the product of the two norms exceeds 14.5 billion even with arbitrary separate constant rescalings of the columns. This is over 70 times the upper bound for the new basis. The [inequality for diagonal scaling](SJSUFull/Basis/Scaling.lean) is general. The lower bounds on those physical readings are explicit hypotheses.

## A restriction on the first variation estimate

The [recurrence](SJSUFull/Basis/Trial.lean) keeps just the positive quadratic error term, the local displacement condition and the matrix guards used in the ordinary linear calculation. It starts at the necessary error for a physical cube of radius $10^{-15}$ in the plane. The proof allows separate estimates every quarter year.

* [Observation](SJSUFull/Basis/Observation.lean) specifies what must hold about transfers from the epoch and between two later times. [Paired](SJSUFull/Basis/Paired.lean) turns these lower estimates into lower bounds on two terms of the scalar recurrence.
* [Spacing](SJSUFull/Basis/Spacing.lean) verifies that the selected steps are disjoint. [Charge](SJSUFull/Basis/Charge.lean) bounds the sum of truncated coefficients using a logarithmic potential.
* [Flow](SJSUFull/Basis/Flow.lean) handles shifts in the time indices. [Limitation](SJSUFull/Basis/Limitation.lean) separates bounds on transfers of the true variational equation from the conditions on an arbitrary candidate frame.
* [Radius](SJSUFull/Basis/Radius.lean) combines the inequalities. [RadiusForward](SJSUFull/Basis/RadiusForward.lean) and [RadiusBackward](SJSUFull/Basis/RadiusBackward.lean) verify the arithmetic of 199 pairs in each direction and derive a contradiction for any admissible scalar recurrence satisfying the transfer estimates. The latter estimates still need the external checks on the orbit and frame. The conclusion concerns this way of bounding the nonlinear error. The second variation theorem uses another estimate.

### A restriction independent of measured transfers

[SJSUShear.ceiling](SJSUFull/Shear/Ceiling.lean) proves that a planar linear [Chain](SJSUFull/Analysis/Chain.lean) satisfying the hypotheses below must have physical radius $\rho<400/T^3$ for an integer $T\ge2000$ years. This proof uses [Newtonian scaling](SJSUFull/Shear/Dilation.lean) to obtain the variation $(2q,-v)-3(t-a)(v,A(q))$ for each time $a$. Its growth forces lower bounds on products of frame and inverse norms at different times.

The assumptions include the central physical orbit and its element bands, $Q=1$, frame bound at most $6$, inverse bound at most $12T$, the uniform local error bounds in [Precision](SJSUFull/Shear/Precision.lean), an epoch discrepancy at most the allowed state mismatch, and an initial allowance at least $\rho$ times the initial inverse bound. The proof allows separate estimates of the matrix norms on every quarter year. No measured variational data are assumed.

[Examples](SJSUFull/Shear/Examples.lean) instantiates the result with the three precision choices. At a million years, this comparison cannot cover a radius of $10^{-15}$. The second variation changes the nonlinear estimate. At a billion years the orbital hypotheses are open. The bound concerns this way of proving confinement and places no upper bound on the actual stable set.

## Larger initial sets in the plane

**Correlated displacements with the original linear proof.** [The region](SJSUFull/Directions/Region.lean) contains the original physical cube and a parallelotope with over $10^{47}$ times that volume. The [determinant](SJSUFull/Directions/Determinant.lean) and [volume comparison](SJSUFull/Directions/Volume.lean) use only standard Lean axioms. The [orbital conclusion](SJSUFull/Directions/Conclusion.lean) uses two Boolean hypotheses, acceptance of the original path and alignment with both starting frames. [One additional compiled decision](../native/region/README.md) checks the alignment. The result does not give a comparably enlarged independent radius in every coordinate.

**The quadratic method.**

[Application.lean](SJSUFull/Quadratic/Application.lean) gives an alternative million-year theorem for the same Newtonian system. It uses a quadratic change of coordinates for the displacement. Its **one numerical hypothesis**, `SJSUQuadratic.Planar.Validated`, requires two sequences of local records, one per time direction. The records must meet the specified tests for the polynomials, inverses, joins, observations and block bounds. The kernel checks the scalar argument and the tests at the initial time for the starting sets. Supplying records for all the local tests remains separate.

| Declaration relative to `SJSUQuadratic.Planar` | Starting set, with the same physical conclusions as `PlanarBridge.fullMillion` |
|---|---|
| `fullExact` | Exact planar center |
| `fullPhysical` | Radius $10^{-15}$ in physical Cartesian coordinates about the exact center |
| `fullCanonical` | Radius $10^{-17}$ in canonical coordinates about the [specified anchor](SJSUFull/Analysis/PlanarData.lean) |
| `fullFrozen` | Radius $10^{-15}$ in physical coordinates about the [listed dyadic vector](SJSUFull/Quadratic/Seeds.lean) |
| `fullInside` | Displacements satisfying the [two linear projection tests](SJSUFull/Quadratic/Projection.lean) |
| `fullCorrelated` | The image of the unit cube under the [given matrix](SJSUFull/Quadratic/Directions.lean), added to the exact center |

* [Transport through a quadratic chart](SJSUFull/Quadratic/Meeting.lean) includes a nonlinear inversion at each endpoint. [Pair](SJSUFull/Quadratic/Pair.lean) identifies the second variation of the force. [Cubic](SJSUFull/Quadratic/Cubic.lean) bounds the remainder. [Segment](SJSUFull/Quadratic/Segment.lean) tests rational polynomials on a whole interval.
* [Tables](SJSUFull/Quadratic/Tables.lean) checks two lists of rational bounds. [Schedule](SJSUFull/Quadratic/Schedule.lean) proves that they pay for each step, including the two occurrences of every shared vertex. [Capture](SJSUFull/Quadratic/Capture.lean) specifies what must match the initial conditions.
* The two initial matrices and the [determinant calculation](SJSUFull/Quadratic/Volume.lean) are checked separately. Comparing volumes uses the numerical units AU and AU/year and says nothing about observational confidence.

## Kepler elements on the same solution

[Joint.lean](SJSUFull/Kepler/Joint.lean) proves simultaneous bounds for the physical elements and for the unperturbed elements `keplerAxis` and `keplerEccVector` of the [proposed target](../../../docs/explorations/sjsu-full-problem-scope.md). The latter use $p_i/\nu_i$ in canonical units. The physical velocity includes the Sun's motion. The theorem `SJSULP.joint` takes a planar `FourBody` result with the displayed physical bounds and gives both sets of observables on that same orbit. It applies to the quadratic results as well. `SJSULP.short` and `SJSULP.shortBox` are closed examples.

| Planet | `keplerAxis` (AU) | Length of `keplerEccVector` |
|---|---|---|
| Jupiter | [5.18, 5.23] | [0.023, 0.066] |
| Saturn | [9.45, 9.66] | [0.001, 0.096] |
| Uranus | [18.96, 19.47] | [0, 0.075] |

[NoCrossing.lean](SJSUFull/Kepler/NoCrossing.lean) gives a componentwise version of the proposed conclusion. It states the lower bounds directly on `bodyVector` and on differences of these vectors. `shortNoCrossing` uses the built-in proof. In [FromQuadratic.lean](SJSUFull/Kepler/FromQuadratic.lean), `SJSULP.thousand` and `SJSULP.million` use the **same** numerical premise for the two complete million-year paths and the canonical radius $10^{-17}$. The 1,000-year theorem there uses a much smaller box than the separate external experiment at $10^{-7}$.

## Replaying a planar calculation

[Closed.lean](SJSUFull/Taylor/Closed.lean) defines `SJSUTaylor.verifyBoth n`, a Boolean with no input files. Here `n` is the number of quarter-year steps **per direction**. The two small [trial frames](SJSUFull/Taylor/Axes.lean) and the stored center determine the calculation. [Analysis.lean](SJSUFull/Taylor/Analysis.lean) proves `million_target` from the single equality `verifyBoth 4000000 = true`. Evaluating this expression at full size is a substantial computation. The build does not evaluate it.

* [The proposer](SJSUFull/Taylor/Step.lean) uses integer Taylor recurrences. It also suggests a rounded inverse and the orbital readings. The acceptance theorem applies to any proposer. A faulty proposal can fail, and a successful proposal has to satisfy the same tests regardless of its origin.
* [The checker](SJSUFull/Replay/Test.lean) uses integer products to multiply polynomials and a weighted sum of absolute coefficients to bound each residual on the entire step. [Score](SJSUFull/Replay/Score.lean) proves the packed sum formula. [Form](SJSUFull/Replay/Form.lean) proves that the reduced widths suffice for the products. [PrefixResult](SJSUFull/Replay/PrefixResult.lean) handles every positive number of steps up to four million.
* [Parallel](SJSUFull/Taylor/Parallel.lean) also accepts two sequences of small checkpoints. Each job takes 10,000 steps. The first state of the next job is the prescribed end of this one. [Checkpoints](SJSUFull/Replay/Checkpoints.lean) tests the displacement from the generated end, [Boundary](SJSUFull/Replay/Boundary.lean) converts it to a norm estimate, and [Charges](SJSUFull/Replay/Charges.lean) counts that cost at most 400 times per direction. The result `parallel_million` requires all 800 checks. This route permits independent rounding at block boundaries.
* [Mixed](SJSUFull/Flex/Mixed.lean) allows the choice of proposal algorithm to vary from block to block. [Adaptive](SJSUFull/Flex/Adaptive.lean) and [Proposals](SJSUFull/Columns/Proposals.lean) stop early when the last coefficients are small, fill the rest with zeros and submit the entire list for testing. [Acceptance](SJSUFull/Columns/Acceptance.lean) proves agreement with the original tests. [Flow](SJSUFull/Flex/Flow.lean) recovers the orbit when all required blocks pass.
* [Block](SJSUFull/Replace/Block.lean) and [Head](SJSUFull/Replace/Head.lean) let a proof using explicit polynomials replace a checked run. [Resume](SJSUFull/Replace/Resume.lean) checks the first interval against the common vertex, independently of the algorithm's internal state. [Conclusion](SJSUFull/Replace/Conclusion.lean) proves the same statements about both trajectories for any admissible combination of blocks.
* [Caps](SJSUFull/Links/Caps.lean) checks a block's two local bounds against its actual time index. [Cover](SJSUFull/Links/Cover.lean) concatenates sequences of blocks using just the exterior vertices. Each append requires equality of the entire common vertex and of its time index. [Result](SJSUFull/Links/Result.lean) gives the physical bound and no-crossing statements for a pair of complete covers.
* [Run](SJSUFull/Schedule/Run.lean) defines `SJSUSchedule.passes` for two checkpoint strings and a plan that selects one algorithm per block. [Range](SJSUFull/Schedule/Range.lean) joins completed subranges. The [soundness theorems](SJSUFull/Schedule/Bridge.lean) apply to any strings, any plan and any prefix of one through 400 blocks in each direction. The full example uses 401 records per direction, each containing 2,592 bytes in lowercase hexadecimal, for 2,078,784 characters per string. The numerical premise includes all intermediate checks.
* For externally generated polynomials, [Application](SJSUFull/Replay/Application.lean) gives an alternative using a finite family of byte records. That route uses equality of the shared records. It makes no assumption about the software that produced them.

All proofs in this package, including the implications for executable tests, use at most the three standard axioms. The [million-year proof record](../native/recorded/README.md) lists the additional compiler assumptions for the numerical checks. [D78](../../../docs/DECISIONS.md#L679-L691) places compiled proofs in a separate opt-in library in KAM-dev.

## Equivalent interval tests

The long calculations spend much of their time multiplying integer encodings of polynomials. For one symmetric force derivative with entries $a,b,c$, set $t=b(x+y)$. Its action on $(x,y)$ is $((a-b)x+t,(c-b)y+t)$. This uses three products, and the same three matrix entries serve all the columns of the frame. The [matrix calculation](SJSUFull/Symmetric/Matrix.lean) also evaluates the derivative at a boundary without constructing a separate list.

For the residual bound, a [signed digit estimate](SJSUFull/Symmetric/Radix.lean) sometimes proves that the upper digits of the integer are zero. The test can then stop summing early. Otherwise it uses the full length.

The [equalities of the two rules](SJSUFull/Symmetric/Equivalence.lean) hold for **every** input, including a rejected proposal. `SJSUFeed.Symmetric.ten_eq`, `long_eq` and `tenGyr_eq` use just the standard axioms. The [native driver](../native/README.md#faster-interval-tests) can use these equalities for any of the four long designs. Every successful numerical block still carries its own compiler assumption.

A [second implementation](SJSUFull/Batched/Arithmetic.lean) packs four coefficients at a time. It shifts a nonzero coefficient's magnitude and handles the sign by addition or subtraction. The [packing identities](SJSUFull/Batched/Laws.lean) include negative coefficients and incomplete groups. The [equivalence theorems](SJSUFull/Batched/Equivalence.lean) give the original Boolean answer on every input, including a rejected proposal. See the [timing comparison](../native/bench/README.md#packing-four-coefficients).

## Build and audit

Use the repository's Lean 4.35.0 toolchain, Git and Python 3.10 or later. The local Lake manifest pins Mathlib and the other transitive dependencies to the same revisions as the parent package. From this directory, populate the Mathlib cache once if needed, then run the serial checker.

```sh
lake exe cache get
python3 -I check.py
```

The [checker](check.py) uses standard Python only. It reads the imports, builds missing targets in dependency order with one Lake invocation at a time, verifies that the application is current and runs [Audit.lean](Audit.lean). The initial build needs the selected KAM modules and the new application. There is no need to build the full core or any other application. On an existing build one can also inspect the declarations directly.

```sh
lake env lean -j1 Audit.lean
```

The audit allows only `propext`, `Classical.choice` and `Quot.sound`. A clean axiom report for a conditional theorem still leaves the hypotheses in its statement. No native reduction or external trajectory checker is part of these proofs. The external programs and long-run traces are outside this application.

## Reproducing a kernel proof from a clean input

After the build, run these commands from this directory. They put the generated file in a new temporary directory. The first call can use ordinary compiled Lean to propose coefficients. The second checks the literal coefficients in the kernel, establishes the physical theorem in both directions and reports its dependencies. Check the exit status of both calls.

```sh
set -e
scratch=$(mktemp -d)
lake env lean -j1 --run Generate.lean 4 > "$scratch/Sample.lean"
lake env lean -j1 "$scratch/Sample.lean"
```

The argument counts **quarter years per direction**. Try 1 for the smallest case. The command above gives a full year on each side. Expect about half a minute of CPU time and several GB of memory for the second command with 4. The example accepts 1 through 10. At 10 the peak resident memory was about 6.1 GiB. Large integer literals make the output unsuitable for browsing. The expected report for `SJSUWords.Sample.checked` lists `propext`, `Classical.choice` and `Quot.sound`. [Result](SJSUFull/PackedInput/Result.lean) defines the conclusion, including a physical radius of $10^{-21}$ and a canonical radius of $7\cdot10^{-24}$.

For a sustained run one can check many files independently. [Step](SJSUFull/PackedInput/Step.lean) proves that the packed checks agree with the original integer tests. [Blocks](SJSUFull/PackedInput/Blocks.lean) enforces the correct comparison bounds at each step index and joins adjacent proofs at **identical** vertices. [Full](SJSUFull/PackedInput/Full.lean) combines two prefixes from the epoch and shows that a full pair supplies `SJSUPacked.FullTest`. The package does not include those large generated files.

## The arithmetic for a specific pair of million-year paths

[Input](SJSUFull/Schedule/Input.lean) embeds the [forward](SJSUFull/Schedule/forward-5bbf63cc.hex) and [backward](SJSUFull/Schedule/backward-696d8b15.hex) numerical literals. This gives a closed arithmetic question with the inputs fixed by this checkout.

```lean
SJSUSchedule.Million.test 400 = true
```

[Confinement](SJSUFull/Schedule/Confinement.lean) proves that this equality is equivalent to the 800 separate block equalities. From it, `exactOrbit`, `physical`, `canonical` and `noCrossing` in that namespace give the two-sided results at the exact planar center, within $10^{-21}$ per physical coordinate, or within $7\cdot10^{-24}$ per canonical coordinate of the rounded anchor, as appropriate. For a shorter test `test n` uses the first `n` blocks in each direction and spans $2500n$ years each way. The regular build checks these implications with the equality as a hypothesis.

**The [native proof](../native/recorded/Through.lean.in#L21-L23) establishes this equality.** The theorem `SJSUNative.Through1000000.completed` combines 400 forward and 400 backward blocks of 2,500 years each. Applying the implications above gives `millionCenter`, `physicalCube`, `canonicalCube` and `separation`. Each conclusion retains the 800 assumptions about compiled evaluation.

Each record contains 12 signed state words of 24 bytes each followed by 144 signed matrix entries of 16 bytes each in row order. The two formats use 160 and 96 fractional bits respectively. Bytes are little-endian, written as lowercase hexadecimal without spaces or a final newline. The backward data use reversed velocities and reversed velocity rows of the variation, so the arithmetic can advance in positive time. There are 401 records per table. Record `k+1` is the terminal target for block `k`. A block checks the discrepancy from that target and the next block starts from it.

The full SHA-256 digests of the two literal files are

| File | SHA-256 |
|---|---|
| `forward-5bbf63cc.hex` | `5bbf63cc78e657217414b61cbf45926b7cb6e42966fb62387f697432819d4005` |
| `backward-696d8b15.hex` | `696d8b15da2a4416b952e8031240a7777bb3f26fc85406149a006507104d8ca8` |

After the build, try the [diagnostic command](RunBlock.lean) from this directory. The first call compares both files against the embedded strings. The others run one interval at a time with each of the three procedures, including an interval near the end of the backward calculation. A sample does **not** make the terminal comparison.

```sh
nice -n 19 lake env lean -j1 --run RunBlock.lean inputs
nice -n 19 lake env lean -j1 --run RunBlock.lean sample forward 0 1
nice -n 19 lake env lean -j1 --run RunBlock.lean sample forward 14 1
nice -n 19 lake env lean -j1 --run RunBlock.lean sample backward 399 1
```

For the complete Boolean of a single block use e.g. `block backward 399` in place of `sample backward 399 1`. This runs 10,000 quarter years including the last comparison. **It can take considerable time** in the interpreter. The command returns a nonzero exit status on failure. Its printed output is diagnostic. A Lean proof has to supply the equalities in `iff_blocks` or prove the full equality directly.

## Reproducing a longer proof in pieces

[Generate.lean](Generate.lean) can also produce a sequence of modules to check one at a time. This example proves three years in each direction and includes the Kepler elements and distance bounds. Start with the same completed build and a fresh directory.

```sh
set -eu
scratch=$(mktemp -d)
lake env lean -j1 --run Generate.lean modules 12 "$scratch"
export LEAN_PATH="$(lake env printenv LEAN_PATH):$scratch"
while IFS= read -r name; do
  file="$scratch/Orbits/$name"
  nice -n 19 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -R "$scratch" -o "$file.olean" "$file.lean"
done < "$scratch/order"
```

Read all the axiom reports. In this example the final two files give six conclusions including `SJSUWords.Orbits.center12`, `joint12` and `separation12`. The ordered list covers four groups of local checks, two compositions and three final modules. It is necessary to check all the dependencies. Each composition requires identical endpoints.

This mode accepts 1 through 10,000 quarter years **per direction**. It uses the first 2,500-year block of the comparison. The largest example takes several CPU hours and several GB of temporary storage. Extending it beyond this block would require changing the comparison row at the prescribed times. The package supplies the composition lemmas and keeps generated proofs out of the build.

[Speed](SJSUFull/Fast/Speed.lean) recovers both value and derivative at a step endpoint using arithmetic on the integer representing a polynomial. [RowNorm](SJSUFull/Fast/RowNorm.lean) groups the inverse tests by row. [Result](SJSUFull/Fast/Result.lean) proves that the faster check is equivalent to the original tests. A small or inaccurate coefficient proposal still has to pass all the checks.

## Errata and deviations

No source error is asserted. The [scope record](docs/ERRATA-AND-DEVIATIONS.md) explains one choice in reading the planar table and one in using the JPL data. Code is distributed under the repository's [Apache 2.0 license](../../../LICENSE). Please cite the original sources of the inputs when using these examples.
