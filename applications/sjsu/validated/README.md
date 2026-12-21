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

## Larger initial sets in the plane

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

[Confinement](SJSUFull/Schedule/Confinement.lean) proves that this equality is equivalent to the 800 separate block equalities. From it, `exactOrbit`, `physical`, `canonical` and `noCrossing` in that namespace give the two-sided results at the exact planar center, within $10^{-21}$ per physical coordinate, or within $7\cdot10^{-24}$ per canonical coordinate of the rounded anchor, as appropriate. For a shorter test `test n` uses the first `n` blocks in each direction and spans $2500n$ years each way. The regular build checks these implications. **It leaves the Boolean equality as a hypothesis.**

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
