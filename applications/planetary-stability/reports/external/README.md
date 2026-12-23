# Evidence for the external calculation through year 250,000

The [summary](../external-250000.json) and
[segment record](../integration-250000.json) concern all ten masses in
[SS9-1969](../../inputs/model.json). The first 200,000 years are exactly
the previous run. Another 50,000 years extend it in the same frame
from the [saved state](../checkpoints-250000.json) at year 200,000.
The initial radius used by this comparison is $10^{-27}$ in the scaled
variables. The dynamic proof that Lean is intended to check has its
own [initial box and target bounds](../../README.md#the-ten-body-claim).

| Segment | Integrator | Starting frame |
|---|---|---|
| 0–125,000 | Fixed degrees | Original |
| 125,000–150,000 | Adaptive | Original |
| 150,000–200,000 | Adaptive | Changed at 150,000 |
| 200,000–250,000 | Adaptive | Same as preceding segment |

All four segments passed the production checks with an end marker.
The external argument uses integer bounds on the steps, followed by
a rational comparison with the `mean` method. A uniform comparison
failed. Using the separate measured bounds for consecutive blocks
succeeded. See [the method](../../continuation/README.md) and
[the validation note](../../notes/validation.pdf) for the numerical
assumptions. The [integer record checks in Lean](../ledger/README.md)
are independent of this last calculation and have narrower conclusions.

## Reading the results

The [exact summary](exact/report-250000-summary.json) gives
32,163,699 accepted steps including 327,398 half steps. Each of the
163,699 subdivisions replaces one ordinary step with two halves.
They bring the total from $128\times 250{,}000$ to 32,163,699. The
[Jacobi calculation](exact/report-250000-jacobi.json) bounds the
largest deviation of any Jacobi semimajor axis from its initial value
by 0.614071451 percent. Heliocentric axes in the Lean target have
different reference values and coordinates.

The external lower bound on every pair distance exceeds 0.24245 AU.
For Neptune and Pluto the [integration bounds](exact/report-250000-integration.json)
alone give a lower bound greater than 17.25942 AU. The
[first search](exact/report-250000-approach.json) for the minimum of
this distance leaves a single candidate year, beginning at 237,190.
[Refining the minimum](minimum/README.md) gives about 17.25942213 AU
at year 237,190.67604. The [rational check](../../checks/minimum.py)
can be repeated from the published polynomial data.

The [separate crossing check](../radial-250000-full.json) counts
**1,782 transverse exchanges** of Neptune and Pluto's radial order.
It verifies that the changes of sign between consecutive anniversaries
account for all crossings here. All candidate years for extra pairs
were resolved. This additional check is needed because the summary
alone allows missed crossings. At the label 575,130 a
[local example](../survey/double/) does contain an extra pair.
Equal distances to the Sun need not imply spatial proximity.

The [comparison with direct collocation](../overlap-250000.json)
checks the same 54 position and velocity components at all 250,001
annual dates. The largest absolute differences by component were
below $7.11\times10^{-15}$ AU and $1.78\times10^{-15}$ AU per year.
Using unrounded dyadic differences at the 1,001 saved dates before
converting to decimals gives maxima below $5.40\times10^{-20}$ AU
and $1.55\times10^{-18}$ AU per year. The earlier 801 entries
are unchanged. These are differences between outputs of two algorithms.
The comparison with the exact orbit comes from the interval argument.

## Reproducing the analyses

Use the [continuation commands](../../continuation/README.md#continue-the-external-calculation-to-250000-years)
from the application directory. Keep the four `results/` directories
intact for any check using `--production`. Those checks include
the build, invocation, successful process exit, frame change, full
checkpoint list and data. These are the original manifests.

| Calculation | Input digests | Output digests |
|---|---|---|
| Orbit enclosure | [Input](report-250000-inputs.sha256) | [Output](report-250000-outputs.sha256) |
| Sampled angles | [Input](tape-250000-inputs.sha256) | [Output](tape-250000-outputs.sha256) |
| Radial ordering | [Input](radial-250000-inputs.sha256) | [Output](radial-250000-outputs.sha256) |
| Conditional continuation | [Input](horizon-250000-inputs.sha256) | [Output](horizon-250000-outputs.sha256) |

These manifests refer to paths in the original working directory.
That layout placed the second basis in `results/balance/`. The
[identical input](../../inputs/b1000000.txt) is in `inputs/` here.
The [record check](../../check.py) matches published data to the
relative names in the manifests. Rechecking all raw files requires
the original data or a new integration. The [portable transfer](TRANSFER.md)
concerns only the states and frames, which suffice to start proof jobs.

For the [last 50,000 years](advance-250000.json), see the
[solver timer](advance-250000.time) and [program hashes](advance-250000-source.sha256).
User and system time add to 25,455.96 CPU-seconds, about 7.07
CPU-hours, including the two threads. The [cost calculation](../../ZOHAR.md#4-the-serial-generator-can-limit-elapsed-time)
uses the single-thread generator in the proof kit. The two timers
measure different executables. Neither is the price of checking
50,000 years in Lean.

## Checks with the published programs

We copied the annual observations, integration logs and checkpoints
to a fresh directory, together with the programs in this release.
Using the same analysis commands without `--production` gave
[these comparisons](recalculation/result.json). This second run
did not have the original binaries and process records. The original
run above did check them.

* All 29 outputs that did not record the production flag were
  byte-identical. They include the exact integration, the crossing
  count, the annual observation tape and the error radii.
* The remaining six JSON files agreed byte for byte after accounting
  for just the change of `"production"` from `true` to `false`.
  The input and output checksum lists themselves are excluded because
  they also describe code and files that differ between the two runs.
* The three enclosing timers show [149.12](recalculation/recompute.time),
  [5.06](recalculation/swaps.time) and [6.84](recalculation/conditional.time)
  CPU-seconds for the main analysis, radial count and conditional
  continuation. These costs do not enter the proof budget.

A [500-year regression test](test500/check.json) moved the frame
change to year 250 **only for that test**. We found that a relative
path to the frame record failed to match an absolute path in the
source manifest. The program now resolves input paths consistently.
With the production checks enabled, both forms of the command
produced the [same result](test500/integration.json). Changing the
frame record in a test copy still caused rejection. The main calculation
keeps the original frame change at 150,000.

## Conditional estimates beyond the last date

[Horizon calculations](../horizon-250000.json) test whether the
existing error estimate would fit into a proposed budget for the
remaining trajectory. The exact [assumptions and allowances](exact/horizon-250000-summary.json)
are grouped by scenario. In `million_mean`, for example, there are
30 hypothetical intervals of 25,000 years after year 250,000.
The bounds on the frame and inverse frame are 4 and $10^9$.
The mean residual bounds are $8\times10^{-42}$ and
$6\times10^{-19}$ for the nominal and variational equations.
The full list, including pointwise limits, is under `assume`.
With an initial scaled radius of $10^{-29}$ the computed input to
this comparison uses about 67.2 percent of the entry allowance.
That is an error budget. It is not a probability of success.

Even the `ten_million_wider_frame` scenario has a positive
conditional allowance at a radius of $10^{-32}$. It requires
390 hypothetical intervals and permits inverse norms up to
$5\times10^9$. Those conditions remain to be verified. They also
differ from the specific constants and full-step tests in the
[Lean target](../../formal/README.md#what-success-would-mean).
This calculation gives neither a trajectory beyond year 250,000
nor a ten-million-year CPU estimate.
