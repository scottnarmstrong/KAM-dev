# Quadratic certificates for planar SJSU

The [integer checker](../../validated/SJSUFull/Tensor/Scan.lean) checks a second variation along the same proposed path and frame that the first-order checker uses. This can enlarge the initial box substantially. The price is extra work at every step. The [four original designs](../quadratic/README.md#four-designs) and [four staged designs through ten billion years](STAGES.md) remain conditional until the checks cover both directions from the epoch.

**The [longer example](block/README.md) covers 2,500 years each way** with the tight billion-year bounds. Its backward half uses 21 prescribed checkpoints and 20 independent proof jobs.

**A shorter example covers 32 years each way.** It uses the billion-year limits and proves confinement and separation for a physical box of half-width $10^{-21}$ over those **32 years**. The first and last indices in [the final proof](example/Result.lean.in) count quarter years. The [assumption report](example/assumptions.txt) lists the three standard axioms and two `native_decide` assumptions for each of six conclusions. The [current duration record](../../../../docs/SJSU.md) uses a separate calculation.

The [parallel driver](CLUSTER.md) fits a single initial chart from independently computed responses. The same driver can distribute the Lean checks inside a cluster allocation.

## Why the initial chart matters

Write a nearby point as $x(t)+F(t)w+Z(t)[w,w]$. For fixed $x,F$ the differential equation for $Z$ is linear with a known forcing. Adding $F(t)W$ for a constant bilinear map $W$ changes the initial chart without changing the forcing. [fit.py](fit.py) stacks the sampled $F(t)$ and chooses $W$ by least squares. This controls an average, so we still test the worst vertex and the residual on every real time interval.

For the first 128 quarters we first propagated from $Z(0)=0$. We then changed the initial chart and scaled $F$ by $15/16$ and $Z$ by $(15/16)^2$ to leave room for both the frame and its inverse. The following numbers are floating-point diagnostics from the [saved measurements](example/records.json), rounded for display. The curvature $H$ is the maximum row sum of absolute values over both positions and velocities, counting off-diagonal entries twice.

| Direction | $H$ with zero start | Fitted $H$ before scaling | $H$ on rerun | Frame norm | Inverse norm divided by $10^9$ |
|---|---:|---:|---:|---:|---:|
| Forward | 19.975 | 0.244 | 0.214 | 2.155 | 9.185 |
| Backward | 18.826 | 0.275 | 0.242 | 2.345 | 8.680 |

The actual proofs use [forward](F.txt) and [backward](B.txt) integer inputs. Neither NumPy nor the choice of fit enters the mathematical argument. No estimate here guarantees that a single initial chart will fit an entire long trajectory.

## What Lean checks

* [The input decoder](../../validated/SJSUFull/Tensor/Wire.lean) reads 78 unordered pairs of frame columns. [The reduction proof](../../validated/SJSUFull/Tensor/Reduction.lean) establishes all 144 ordered comparisons, including the sign change for reversed planet pairs. This lets the implementation reuse contractions and symmetric matrix products.
* The [gravity test](../../validated/SJSUFull/Tensor/FactorProof.lean) checks the four independent entries of half the Hessian on each of six edges. [The column proof](../../validated/SJSUFull/Tensor/ColumnProof.lean) and [the error estimate](../../validated/SJSUFull/Tensor/Local.lean) bound the error of each mixed column by $1/(2\cdot10^{12})$. Summing gives a residual below $10^{-10}$ in the bilinear norm. The weighted polynomial tests cover the entire quarter year.
* [The endpoint proof](../../validated/SJSUFull/Tensor/Link.lean) requires an exact left value. At the right endpoint each rounded chart entry can change by at most $2^{52}$ grid units. Including rounding and all ordered pairs costs at most $10^{-11}\|w\|^2$. The extra first-order restart allowance is available only at multiples of 10,000 quarters.
* [Soundness](../../validated/SJSUFull/Tensor/Sound.lean) gives a segment from a successful Boolean test. Adjacent segments must agree on their **state, frame and quadratic array**. The [original](../../validated/SJSUFull/Tensor/Result.lean) and [staged](../../validated/SJSUFull/Stages/Result.lean) conclusions require two matching lengths, both starting at the epoch. Each conclusion has exactly the duration proved. The checker uses the stricter Giga first-order bounds and the $10^{-10}$ second-order bound for all eight designs.

These implications have only standard Lean axioms. A numerical piece uses one compiled decision. The separate Rust/C and C++/GMP executables supply candidate polynomials. Lean loads only the compiled Lean checker and its usual runtime dependencies. As with the [first-order engine](../README.md), use a trusted checkout, build, storage and workers. Hash comparisons detect changes in saved files. They do not authenticate a worker.

## Replay the example

Use the [normal build instructions](../README.md#start-with-a-short-test) for the opt-in application. From `applications/sjsu/native`, set `work` to a fresh absolute scratch path outside the checkout. Install a C++17 compiler and GMP development headers, including `gmpxx.h`. Use `--with-c` instead of `--with-rust` to omit Rust. The helper also accepts `CXX`, `GMP_CFLAGS` and `GMP_LIBS` for a local GMP installation.

```sh
python3 -I tensor/test.py
python3 -I tensor/receipt.py
python3 -I sjsu.py build --engine "$work/base" --with-rust
python3 -I tensor/runtime.py --engine "$work/base" --out "$work/quadratic"
python3 -I tensor/proof.py example --runtime "$work/quadratic" --out "$work/example"
python3 -I tensor/receipt.py --runtime "$work/quadratic" --out "$work/example"
python3 -I tensor/proof.py audit --runtime "$work/quadratic" --out "$work/example" \
    SJSUNative.Q1000both0To128 --regenerate
```

The first two commands only inspect stored data and test the driver. Use a fresh output directory to recompile each decision. An audit checks the proof sources, files, joins and names in every assumption report. `--regenerate` additionally regenerates the proposed polynomial streams, checking their digests and computed endpoints. Output directories are resumable for the same engine, endpoints, settings and partition.

## Further checks

```sh
python3 -I tensor/test.py --runtime "$work/quadratic"
python3 -I tensor/test.py --runtime "$work/quadratic" --designs
python3 -I tensor/receipt.py --runtime "$work/quadratic" --out "$work/samples" --samples
```

The first command joins smaller pieces and tests corrupted coefficients, endpoints, incomplete streams, surplus input and the exact boundary of the chart tolerance. The second runs a quarter year each way under each design. It then tests an initial chart of norm $5/8$ under the original and the staged bounds. The last checks four **isolated** eight-year pieces starting at proposed forward dates of 300,000,000, 372,225,000, 381,950,000 and 387,000,000 years. Each uses a local fit and the [saved first-order sample](../bench/late-inputs.json) with its frame scaled by $5/8$. No proof connects these starts to the epoch or to one another.

## Check a supplied interval

A `.pin` file has 21,312 bytes. Start with one [first-order row](../plan.py) of 2,592 bytes. The 12 state entries are signed little-endian 24-byte integers at scale $2^{160}$, followed by 144 row-major 16-byte frame entries at scale $2^{96}$. Append 936 [encoded chart entries](inputs.py) at scale $2^{96}$, in output row order and then lexicographic order of pairs $i\le j$. Add $2^{119}$ to each signed integer and store twenty low-to-high six-bit digits as ASCII codes 33 through 96. As in the first-order checker, reverse the velocities and the corresponding velocity rows of the frame for the backward initial data.

To generate two **candidate** starting points, install NumPy and run [fit.py](fit.py). The default fit uses the first 128 quarters and the same scaling as the example. The floating-point fit can vary across machines. The proof always checks the actual integers it receives.

```sh
for side in F B
do
    python3 -I tensor/fit.py --runtime "$work/quadratic" --side "$side" --out "$work/$side.pin"
    python3 -I tensor/proof.py series --runtime "$work/quadratic" --out "$work/pieces" \
        --design 1000 --side "$side" --input "$work/$side.pin" --start 0 --end 128 --unit 64
done
python3 -I tensor/proof.py join --runtime "$work/quadratic" --out "$work/pieces" \
    SJSUNative.Q1000F0To128 SJSUNative.Q1000B0To128
```

`--start` is inclusive and `--end` exclusive, in quarters. Choose `10`, `100`, `1000`, `broad` or [a staged option](STAGES.md#four-schedules) for `--design`. A series joins pieces of one fixed size `--unit`, at most 10,000. This size must divide `end - start`. Sizes of 250 or 500 keep the temporary files smaller. Supply `--target right.pin` to require a prescribed final endpoint. To distribute work, check disjoint series in separate jobs using the same output directory and identical shared endpoints. Then join adjacent proofs in order, pairing neighboring intervals at each level. The final join takes the forward prefix first. Every join checks that the piece sizes and designs agree.

The default quadratic proposals have 28 coefficients for each edge component and 13 acceleration coefficients per mixed column. Use `--terms` and `--order` to change those lengths, and `--retry` to select longer first-order polynomials. Use a fresh directory for a different trial. Invalid input or a rejected piece stops the job.

## Cost of the short run

The two 128-quarter proofs used 0.554 CPU seconds for the Rust/C first-order proposals, 8.385 for the C++ quadratic proposals and 39.995 for Lean. The final join took another 5.362. These are measurements of one short run on a shared machine. Holding its cost per step fixed gives **about 425,000 CPU hours** for eight billion quarters, excluding joins, fitting, checkpoint generation, retries and audit. The [first-order estimate](../bench/README.md#matched-trials-at-four-durations) has a much smaller radius and requires no curvature calculation. Longer blocks can give a different rate.

A full quadratic run requires compatible state, frame **and chart** checkpoints in both directions. The [first-order tools](../checkpoints/README.md) propose the first two. The [parallel chart fit](CLUSTER.md) proposes the third and the proof driver tests the resulting joins. Long runs still need a successful fit, a passing replay and a final audit.
