# Try a supplied basis on a saved orbit

A pilot can be expensive to repeat. If its samples include a moving frame, you can test another set of initial directions on the same sampled path without advancing the equations again. Use this to compare fits or to prepare the [checkpoint corrections](../README.md#pilot-and-parallel-corrections) with a chosen basis.

The [reader](../axes.py) uses a plain matrix of 144 signed decimal integers in row order, on 12 rows of 12 or a single line. Each entry is the physical value multiplied by $2^{60}$. **Columns** are the initial directions. **Rows** are Jupiter, Saturn and Uranus with two coordinates each, first the positions and then the velocities. Use ordinary physical velocity signs for both directions. The importer reverses the last six rows once when constructing a backward proof checkpoint. It takes the initial state from Lean's [example](../../../validated/SJSUFull/Ten/Examples.lean), independently of the supplied matrix.

See [the billion-year basis trial](billion/README.md) for a comparison against archived Taylor samples, short proofs using both directions and a way to import a fitted quadratic chart.

## An example you can run

From `applications/sjsu/native` run

```sh
b=checkpoints/basis
python3 -I checkpoints/test_axes.py
python3 -I checkpoints/axes_exact.py --side F --million-years 100 \
    --axes "$b/forward.txt" --snapshots "$b/samples.txt"
python3 -I checkpoints/axes.py inspect --side F --million-years 100 \
    --axes "$b/forward.txt" --snapshots "$b/samples.txt" --guard 1.15
```

These commands do not integrate a trajectory or write a correction plan. The short test creates temporary files. The first two use just Python 3.10 or later. The third uses NumPy. [The sample file](samples.txt) contains 11 records selected at equal intervals from a 100-million-year forward Taylor pilot. The [supplied basis](forward.txt) was fitted on a separate run initialized with a different frame. Both runs use the same planar model and epoch.

| Samples | Spacing in years | Largest frame norm $B$ | Largest inverse norm $C$ | $BC/T$ |
|---:|---:|---:|---:|---:|
| 11 | 10,000,000 | 2.2640 | 742,382,070 | 16.8072 |
| 4,001 | 25,000 | 2.4483 | 800,247,163 | 19.5927 |

Here $T=10^8$ years. In the denser file the largest frame norm occurred at year 99,700,000 and the largest inverse norm at year 96,925,000. The two maxima are taken separately. Even this denser set of samples can miss larger values. A [comparison inside 13 gaps](watch/README.md) found an inverse peak 23.5% higher and tested a new set of column lengths.

[The record](observed.json) includes the two input digests, exact fractions for the peaks and both summaries. The short test recomputes the 11-sample result and checks the arithmetic in the denser report. To reproduce the denser calculation, substitute the full `forward-100.snap` identified by its digest. Only the small sample is included in this repository.

## What the two calculations check

Write $X(t)$ for the saved frame, $A=X(0)$ and $D$ for the candidate initial matrix in physical units. Along the same linearized equation the candidate frame is $Y(t)=X(t)A^{-1}D$. Its inverse is $D^{-1}A X(t)^{-1}$. The comparison reports maximum absolute row sums.

When the data cover a prefix, the two ratios have different denominators. `BC_over_T` uses the duration of the samples. In the command-line output, `target.BC_over_target` uses the duration selected by `--million-years`. For 100 million years of data and a billion-year target the first ratio is ten times the second. The same convention applies to `C_over_T` and `target.C_over_target`. Neither ratio includes the inverse guard.

* [The exact calculation](../axes_exact.py) adds the two parts of each stored binary64 entry as rational numbers. It checks every matrix inverse by integer multiplication and selects each maximum before rounding for display. This is exact for **the parsed samples**. The orbit and variational data in the pilot have numerical errors.
* [The faster comparison](../axes.py) uses the leading binary64 values as in the original fit. It reports $B$, $C$, their dates and the maximum computed inverse residual $\|I-Y^{-1}Y\|_\infty$. The optional `--guard` multiplies $C$ by a chosen factor $g$ **only** for the sensitivity calculation. A factor of 1.15 tests a hypothetical 15% increase. It supplies no interpolation or error bound.

If the limits are $B_*$ and $C_*$, multiplying every column of $D$ by a positive $s$ suggests the interval

$$
g C/C_* \le s \le B_*/B .
$$

An empty interval flags a difficulty with uniform scaling. Changing the relative column lengths or refitting directions may help. The script compares the sampled norms against the initial choices of [linear](../../../validated/SJSUFull/Giga/Plans.lean), [reserve](../../../validated/SJSUFull/Reserve/Plan.lean), [quadratic](../../../validated/SJSUFull/Tensor/Node.lean) and [staged quadratic](../../../validated/SJSUFull/Stages/Plans.lean) limits where applicable. These are diagnostic comparisons to the bounds for the requested design duration, even on shorter inputs. No rescaling is applied automatically. A pass here cannot establish the interval residuals, invertibility tests, chart bounds, joins or nonlinear estimates.

## Use a supplied basis in a new correction run

To export an initial matrix from a previous fit, use its one-row epoch file. The command rejects an input that does not lie on the $2^{-60}$ grid. Use the same time direction for exporting and importing.

```sh
python3 -I checkpoints/axes.py export --epoch "$work/fit-F/rough/epoch.bin" \
    --side F --out "$work/choice.txt"
```

Use a complete [resampling cache](../README.md#parallel-restart-from-sparse-pilot-data). Set `cache` to its path. This example uses a 100-million-year forward design. Choose a fresh directory, a basis fitted to the intended horizon and the correct cache for each direction.

```sh
d="$work/new-F"
python3 -I checkpoints/axes.py inspect --side F --million-years 100 \
    --axes "$work/choice.txt" --cache "$cache" --out "$d"
```

With `--cache` the engine and correction tools come from the saved plan. A missing gap prevents publication of the new directory. You can also start from a dense `--snapshots` file by passing `--engine` and `--tools`. For corrections, the distance between entries must divide 2,500 years. The 11 samples above are much too far apart for this. Without `--out` neither method writes a correction directory.

Continue with [the correction passes](../README.md#pilot-and-parallel-corrections) on the new directory. The supplied basis enters only the epoch matrix. All joins must still pass and the resulting table must be checked in Lean. Keep the two directions and all previously successful proofs separate from this new plan.

## Test the connection to Lean

Follow the [engine build](../../README.md#start-with-a-short-test) with `--with-c` or `--with-rust` and build the [checkpoint tools](../README.md). Run

```sh
python3 -I checkpoints/test_axes.py --tools "$work/propose" --engine "$work/engine" --replay
```

This tests the backward signs, a changed basis, direct and restarted tables, rejection of missing data and both sets of corrections. It checks the resulting two years each way with four `native_decide` decisions and three joins. The usual [native trust assumptions](../../README.md) apply. The test uses a short independent example. The 100-million-year numerical proof remains open.
