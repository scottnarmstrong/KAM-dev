# Validated integration of the Sun, Jupiter, Saturn and Uranus

This opt-in Lean application proves a way to control errors along the **unaveraged Newtonian four-body flow**. It contains a complete planar calculation for a quarter year on each side of the epoch. The million-year statements are **conditional on finite arithmetic tests**. The kernel checks the implications, the initial data and the reduction of the supplied block summaries. It does not check the eight million quarter-year steps across both time directions for either million-year model.

Start with [the research note](../../../docs/explorations/sjsu-full-validated-integration.md) for the numerical experiments. Read [FullSJSU.lean](SJSUFull/Bridge/FullSJSU.lean) for the exact statements and [BarycentricResult.lean](SJSUFull/Bridge/BarycentricResult.lean) for the meaning of `FourBody`. This package imports a small part of the KAM library. It is separate from the [sealed theorem for the secular polynomial](../../../docs/results/SJSU.md).

## Results

The following names are relative to `SJSUAnalysis`. A physical box bounds each component of the Sun-relative positions in AU and velocities in AU/year. A canonical box uses the project's scaled positions and momenta. The masses are fixed.

| Declaration | Years | Starting set | Remaining numerical premise |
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

The adjacent annuli are separated by at least 3.06284 and 7.24913 AU. The two longer implications use [wider bounds](SJSUFull/Rational/RationalTargets.lean). These results concern specified mathematical models. They make no claim of observational accuracy or stability for all time.

## Proof outline

* **Transport.** Write the initial error on each step in a basis transported by the variational equation. [Step](SJSUFull/Analysis/Step.lean) gives local existence. [Transport](SJSUFull/Analysis/Transport.lean) subtracts the transported variation before bounding the nonlinear remainder. [Join](SJSUFull/Analysis/Join.lean) accounts for endpoint discrepancies and the inverse of the next frame. The old radius has coefficient one in the resulting recurrence. [Chain](SJSUFull/Analysis/Chain.lean) connects successive solutions.
* **Initial conditions.** [Table](SJSUFull/Analysis/Table.lean) defines the planar center through Kepler's equation. [InitialValues](SJSUFull/Analysis/InitialValues.lean) checks its conversion to two fixed grids. [Conversion](SJSUFull/Analysis/Conversion.lean) treats the canonical cube. [SpatialData](SJSUFull/Analysis/SpatialData.lean) specifies a separate inclined example. [Models](SJSUFull/Analysis/Models.lean) fixes the masses and the factor `l` from years to project time units.
* **Concrete local tests.** [PackedRecords](SJSUFull/Polynomial/PackedRecords.lean) gives the integer premise. It requires a trace in each direction, including tests at every vertex, on every quarter-year polynomial and at the joins. The tests allow a choice between coefficient bounds and weighted sums. [RationalTrace](SJSUFull/Rational/RationalTrace.lean) gives another interface for arbitrary finite polynomial degrees. Both express conditions on numerical data. Neither assumes the existence or the stability of an exact trajectory.
* **Closed examples.** The coefficients are literals. [EpochStep](SJSUFull/Polynomial/EpochStep.lean) and [PreviousStep](SJSUFull/Polynomial/PreviousStep.lean) check the first two steps from time zero. [RevisitTest](SJSUFull/Polynomial/RevisitTest.lean) gives an additional isolated step for which a coefficient test fails and the weighted test succeeds. This isolated step does not supply a trajectory from time zero to that point.
* **Long intervals.** [PlanarSummary](SJSUFull/Arithmetic/PlanarSummary.lean) and [SpatialSummary](SJSUFull/Arithmetic/SpatialSummary.lean) check 400 block records in each direction. The summaries give the comparison constants and the outer bounds for the observations. They cannot establish the provenance of the records. [ContinuousBands](SJSUFull/Analysis/ContinuousBands.lean) passes from vertex estimates to all times. [RationalLong](SJSUFull/Rational/RationalLong.lean) instead uses uniform requirements for the two longer horizons.

## Replaying a planar calculation

[Closed.lean](SJSUFull/Taylor/Closed.lean) defines `SJSUTaylor.verifyBoth n`, a Boolean with no input files. Here `n` is the number of quarter-year steps **per direction**. The two small [trial frames](SJSUFull/Taylor/Axes.lean) and the stored center determine the calculation. [Analysis.lean](SJSUFull/Taylor/Analysis.lean) proves `million_target` from the single equality `verifyBoth 4000000 = true`. Evaluating this expression at full size is a substantial computation. The build does not evaluate it.

* [The proposer](SJSUFull/Taylor/Step.lean) uses integer Taylor recurrences. It also suggests a rounded inverse and the orbital readings. The acceptance theorem applies to any proposer. A faulty proposal can fail, and a successful proposal has to satisfy the same tests regardless of its origin.
* [The checker](SJSUFull/Replay/Test.lean) uses integer products to multiply polynomials and a weighted sum of absolute coefficients to bound each residual on the entire step. [Score](SJSUFull/Replay/Score.lean) proves the packed sum formula. [Form](SJSUFull/Replay/Form.lean) proves that the reduced widths suffice for the products. [PrefixResult](SJSUFull/Replay/PrefixResult.lean) handles every positive number of steps up to four million.
* [Parallel](SJSUFull/Taylor/Parallel.lean) also accepts two sequences of small checkpoints. Each job takes 10,000 steps. The first state of the next job is the prescribed end of this one. [Checkpoints](SJSUFull/Replay/Checkpoints.lean) tests the displacement from the generated end, [Boundary](SJSUFull/Replay/Boundary.lean) converts it to a norm estimate, and [Charges](SJSUFull/Replay/Charges.lean) counts that cost at most 400 times per direction. The result `parallel_million` requires all 800 checks. This route permits independent rounding at block boundaries.
* For externally generated polynomials, [Application](SJSUFull/Replay/Application.lean) gives an alternative using a finite family of byte records. That route uses equality of the shared records. It makes no assumption about the software that produced them.

All proofs in this package, including the implications for executable tests, use at most the three standard axioms. The [research note](../../../docs/explorations/sjsu-full-validated-integration.md) reports a separate native experiment. Its proof files and compiled artifacts are outside this package, in keeping with [D77](../../../docs/DECISIONS.md).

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

## Errata and deviations

No source error is asserted. The [scope record](docs/ERRATA-AND-DEVIATIONS.md) explains one choice in reading the planar table and one in using the JPL data. Code is distributed under the repository's [Apache 2.0 license](../../../LICENSE). Please cite the original sources of the inputs when using these examples.
