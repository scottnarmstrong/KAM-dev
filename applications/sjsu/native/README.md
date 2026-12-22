# SJSU native proofs

**The [million-year Lean certificate](recorded/README.md) covers the full planar Newtonian equations of the Sun, Jupiter, Saturn and Uranus.** It proves confinement for one million years in each direction for a specified initial state and a small box around it, at fixed masses. The Sun moves and the equations retain all six gravitational interactions. See [SJSU HQ](../../../docs/SJSU.md#what-stability-means-here) for the bounds, [the research note](../../../docs/explorations/sjsu-full-validated-integration.md) for the mathematics and [D78](../../../docs/DECISIONS.md#L679-L691) for the trust policy.

Each numerical piece has a Lean proof by `native_decide`. It adds one assumption about compiled evaluation, including the Lean and C compilers, runtime and large-integer arithmetic. The [mathematical implications](../validated/README.md) require at most `propext`, `Classical.choice` and `Quot.sound`. Joining pieces introduces no further compiler assumptions. The final audit checks the names of all expected assumptions for every reported conclusion. Neither core nor sealed proofs import this library.

All nine [final conclusions](recorded/Through.lean.in) use the same 800 compiled decisions, one for each 2,500-year block. The record includes the final Lean module, source and input digests, the axiom reports and commands for an independent replay. Use the [timing data and calculator](bench/README.md) to estimate the CPU hours and wall time of a proposed run.

For longer targets, [Zohar’s numerical experiments](../conditioning/README.md) supply candidate starting coordinates. Our [Lean tests with the billion-year inputs](checkpoints/basis/billion/README.md) cover the first 2,500 years each way with the linear method and 125 years each way with a quadratic correction. A billion-year certificate remains open.

[Kernel replay](kernel/README.md) passed for the million-year proof and the larger region, including their imported declarations. The guide explains how to keep proof terms on new jobs, export them and verify them with Lean 4.35.0. Kernel replay retains all the compiled numerical assumptions.

For any completed prefix of the original planar schedule, [one extra check](region/README.md) enlarges the initial region by allowing correlated position and velocity changes. The geometric volume comparison uses only standard axioms. The [full orbit conclusion for this region](region/Region1000000.lean.in) uses 801 compiled decisions.

An optional [quadratic checker](tensor/README.md) verifies a second variation on the same polynomial data as the first variation. See the [limits](quadratic/README.md) for what this would buy at long times. The [longer example](tensor/block/README.md) covers 2,500 years in each direction with the billion-year bounds. The [parallel quadratic driver](tensor/CLUSTER.md) can generate chart checkpoints and check the resulting pieces inside a Slurm allocation.

## Start with a short test

Use Linux with a shared filesystem, Python 3.10 or later, elan and the repository's Lean 4.35.0 toolchain. Build [the opt-in application](../validated/README.md#build-and-audit) once. A cold build takes time. From the repository root, choose a **new shared scratch directory outside the checkout**. Keep the checkout, build and toolchain at identical absolute paths for all workers.

```sh
cd applications/sjsu/validated
lake exe cache get
python3 -I check.py
cd ../native
work=/absolute/path/to/new/shared/sjsu
python3 -I sjsu.py build --engine "$work/engine"
python3 -I sjsu.py smoke --engine "$work/engine"
python3 -I test.py
```

[Smoke.lean](SJSUNative/Smoke.lean) checks **one year in each direction** under the ten-million-year rules. It proves confinement for the exact center and a physical box of radius $10^{-25}$. Its three reports must each list the standard axioms and the two compiler assumptions. `test.py` without flags checks the layouts without running Lean. Nothing here submits jobs or starts a long replay.

[engine.py](engine.py) compiles the integer part of the checked Lean application and [DirectPath.lean](SJSUNative/DirectPath.lean) into a shared library using `leanc`. This avoids interpreting the integer arithmetic during `native_decide`. It loads no hand-written C into Lean. Check out a trusted revision and build the engine yourself. Source digests detect accidental changes. They cannot establish that the compiler, the compiled library or a worker is honest.

## Reproduce the first pair of million-year blocks

[The forward proof](SJSUNative/BlockF000.lean) and [the backward proof](SJSUNative/BlockB000.lean) each check 10,000 quarter-year intervals using the [committed tables](../validated/SJSUFull/Schedule/Input.lean). [The joint proof](SJSUNative/Through2500.lean) joins the two results. Allow several minutes per direction.

```sh
run="$work/first"
python3 -I sjsu.py prepare --engine "$work/engine" --out "$run" --million-years 1 --pieces 1
python3 -I sjsu.py job --out "$run" --stage 0 --id 0
python3 -I sjsu.py job --out "$run" --stage 0 --id 1
python3 -I sjsu.py job --out "$run" --stage 1 --id 0
python3 -I sjsu.py audit --out "$run"
```

Preparing a plan only writes the inputs and job description. `--million-years` selects the mathematical bounds, while `--pieces` gives the number of pieces **per direction**. By default a piece spans 2,500 years. Increasing `--pieces` to 400 in a new directory prepares all 800 checks. [million.py](million.py) generates the individual Lean modules from the same templates as the checked-in first pair. It also generates the final proof of `SJSUSchedule.Million.test 400 = true`, exact-orbit and box results, and separation. Building a plan or generating that source alone proves nothing. Inspect any planned module with `source`. For example, the following commands print the last backward block and the million-year conclusion, without running any Lean proof.

```sh
python3 -I sjsu.py prepare --engine "$work/engine" --out "$work/million" --million-years 1 --pieces 400
python3 -I sjsu.py source --out "$work/million" --stage 0 --id 799
python3 -I sjsu.py source --out "$work/million" --stage 4 --id 0
```

### Test the final Lean module before a large allocation

Run `python3 -I bench/templates.py --engine "$work/engine"` to try the final proofs for all five target durations. For just one use `--million-years 100`, for example. The [test](bench/templates.py) takes the two entire paths as hypotheses and checks the conclusions and their printed axioms. This catches problems in the final proof template before generating all the blocks. No integration takes place. It cannot check memory use in the final assembly or establish that a path satisfies its tests.

## Prepare a longer run

For the longer theorems each direction needs its own ordered file of proposed checkpoints. There is one extra record at the end. See [the checkpoint generator and diagnostics](checkpoints/README.md) and [the input format](#checkpoint-format) below. The full plans use these dimensions.

| Option | Years each way | Pieces each way | Total compiler assumptions | Physical radius |
|---:|---:|---:|---:|---:|
| 1 | 1,000,000 | 400 | 800 | $10^{-21}$ |
| 10 | 10,000,000 | 4,000 | 8,000 | $10^{-25}$ |
| 100 | 100,000,000 | 40,000 | 80,000 | $10^{-28}$ |
| 1000 | 1,000,000,000 | 400,000 | 800,000 | $10^{-31}$ |
| 10000 | 10,000,000,000 | 4,000,000 | 8,000,000 | $10^{-34}$ |

The numerical premises for the four longer horizons remain open. Option `10000` uses the [integer checks for ten billion years](../validated/SJSUFull/TenGyr/Result.lean). It keeps the 160-bit state and 96-bit frame grids, and uses 192 fractional bits for the inverse-cube calculations. By default Lean computes these refined weights from the proposed position polynomial. A [faster option](refined/README.md) supplies the weights from C/GMP and checks them in Lean. It uses `--with-refined` at build time and `--method c --refined` when preparing a plan. [HighTrace](../validated/SJSUFull/Long/HighTrace.lean) gives a separate comparison with different rational hypotheses.

To check the tightest settings on a small example, run `python3 -I test.py --engine "$work/engine" --million-years 10000` using an engine built with `--with-c`. This checks 1.5 years each way with both methods and joins the proofs. A full table would need four million pieces per direction. The final assembly and the accuracy of very late checkpoints have yet to be demonstrated at this scale.

```sh
run="$work/ten"
python3 -I sjsu.py prepare --engine "$work/engine" --out "$run" \
    --million-years 10 --pieces 4000 \
    --forward "$work/forward.bin" --backward "$work/backward.bin"
python3 -I sjsu.py show --out "$run"
python3 -I slurm.py --out "$run" --capacity 1000 --throttle 256 > "$work/submit.sh"
```

Inspect the generated script and choose resource requests for your site. [slurm.py](slurm.py) only prints commands. On the cluster, `bash "$work/submit.sh"` submits the arrays, forwarding extra arguments such as `--account`, `--time`, `--mem` and `--partition` to `sbatch`. Use a site-specific node-local `TMPDIR` for intermediate files. Size the final job for the full axiom report. Test a short plan before reserving a large allocation.

With fanout 16 the ten-million-year plan has 8,000, 500, 32, 2 and 1 jobs in successive stages. At stage zero, IDs `2*k` and `2*k+1` check piece `k` forward and backward. The [worker](worker.sh) takes an explicit array offset. `--capacity` limits the size of each array, `--throttle` limits its concurrent tasks and `--group` runs consecutive jobs serially per task. The next array waits for the entire preceding array to succeed. This simple ordering can leave cores idle near the end of each array. See the [Slurm job array documentation](https://slurm.schedmd.com/job_array.html).

```sh
python3 -I sjsu.py status --out "$run"
python3 -I sjsu.py audit --out "$run"
```

`status` only counts available records and lists missing jobs. An audit rechecks the pinned project sources, tables, recorded proof files, public Lean objects, dependency hashes and axiom lists. It rejects a missing piece. The plan fingerprints the local `SJSUFull` and imported `KAM` sources and objects, including the mathematical imports used at assembly. The Mathlib and toolchain dependencies must come from a trusted, stable build. We pin the Lake manifest and Lean binary and rely on the same installation throughout the run. The audit also relies on trusted worker outputs. An independent replay builds a fresh engine and recomputes the proofs. Repeating a job validates a completed result before reusing it. If inputs or code must change, prepare a new plan.

**Before committing a full allocation**, [sample a few real proof jobs](bench/README.md#try-selected-blocks-first) near the epoch, inside the interval and at the far ends. With external checkpoint tables the sample can include both sides of the largest frame and proposed inverse row sums. All successful jobs count toward the chosen plan.

**Recovery after a failed Slurm task.** A retry submitted under a new job ID does not satisfy the existing downstream `afterok` dependencies. Inspect the failed job and its dependents. If your site permits requeuing and the dependency is still valid, requeue the original task. Otherwise clear the blocked jobs according to local procedures and submit a fresh chain against the same plan. It will reuse verified results. See Slurm’s [dependency rules](https://slurm.schedmd.com/sbatch.html#OPT_dependency).

## One allocation for many proof jobs

With a large reserved pool of cores, use the [allocation launcher](allocation/README.md) to run one Slurm step per level of the proof tree. It can split a large stage into disjoint ranges and resume partial runs. The [estimator](allocation/estimate.py) accounts for idle slots in the final round of checks.

The driver verifies a long join by reading the printed list of assumptions one line at a time. It checks each complete private name, direction and endpoint. A [bit for each expected block](reports.py) detects repeated and missing entries, even if the order changes. Each claim must also have exactly the three standard axioms. The originals of all reports are retained. The final job still has to build the Lean objects and print those reports.

```sh
python3 -I bench/test_reports.py
python3 -I bench/test_reports.py --large
```

The second command generates about 56 MB of temporary **synthetic text** for six claims with 80,000 compiler assumptions each. The Python process used about 20.4 MiB of peak resident memory during the initial Linux test. The test measures no Lean assembly costs. The production reports, joins and shared filesystem at this scale still need measurement.

## Checkpoint format

Each file contains exactly `pieces + 1` records in time order away from the epoch. Each 2,592-byte record is the binary equivalent of one [hexadecimal record](../validated/SJSUFull/Schedule/Run.lean). It contains 12 signed 192-bit words for the state and 144 signed 128-bit words for the frame. Use little-endian two's complement, with no headers, separators or padding. [pack and unpack](plan.py) operate on the **stored integers**, before physical rescaling. Use the same state and row order as the [numerical examples](../validated/SJSUFull/Ten/Examples.lean). The backward table starts with reversed velocities and uses the corresponding reversed velocity rows of the frame.

A piece can be shorter than a block when `--unit` divides 10,000. The duration then becomes `pieces * unit / 4` years per direction. Inside a block, proposed endpoints must be identical across the join. At a block boundary a rigorously budgeted mismatch is allowed between the generated endpoint and the prescribed next checkpoint. The two neighboring proofs still use exactly the same prescribed checkpoint. A late segment can only contribute to an orbit theorem after every preceding one has passed.

## Optional C/GMP proposals

Jaume suggested trying a compiled external generator. Install a C11 compiler and GMP development headers. Build a fresh engine with `--with-c`. For a nonstandard GMP installation, set `GMP_CFLAGS` and `GMP_LIBS`. The optional generator is a separate process. Lean receives a proposed coefficient string and applies its [own checker](../validated/SJSUFull/Feed/Sound.lean) before proving the same [segment proposition](../validated/SJSUFull/Feed/Join.lean) as the direct method.

```sh
python3 -I sjsu.py build --engine "$work/fast" --with-c
python3 -I test.py --engine "$work/fast"
python3 -I demo.py --engine "$work/fast" --out "$work/demo"
python3 -I sjsu.py prepare --engine "$work/fast" --out "$work/mini" \
    --million-years 10 --pieces 3 --unit 2 --fan 2 --method alternate \
    --forward "$work/demo/F.bin" --backward "$work/demo/B.bin"
```

The optional test runs an entire mixed proof through ±1.5 years, checks repeatability, attempts premature assembly, and tests rejection of altered data. The separate demo plan uses the same dimensions. `--method direct` uses Lean to generate the proposal. `c` requires a C proposal. `alternate` exercises both. `auto` retries a failed C proposal with Lean on the **same endpoints**. C hints stay in local scratch. `audit --regenerate` recomputes and compares their digests.

In four complete blocks at the 100-million-year settings the proposal file occupied 781–783 MB per worker. We observed up to 2.35 GB of local scratch use and about 2.7 GiB of resident memory during the block jobs. The default direct method avoids this transfer. Measure the requirements of both methods and the final assembly at your site.

### Optional Rust acceleration

The [Rust producer](rust/README.md) speeds up the variation recurrence in the C/GMP executable. Build a fresh engine with `--with-rust` and prepare with `--method c`. A separate switch on `checkpoints/tools.py` enables the same recurrence for endpoint generation. Both programs fall back to GMP when a coefficient is too large.

The paired short tests saved 22.8% and 24.2% of **proposal** CPU time at the 10-million-year and 100-million-year settings. At the billion-year settings the [matched experiment](bench/README.md#one-billion-years-with-rust) saved 26.8% of block CPU time against direct Lean. C/GMP and the Rust variant were within 0.5% of each other in mean time.

## A larger inverse limit at one billion years

The [alternative plan](reserve/README.md) allows a proposed inverse norm of 26 billion in place of 11 billion and reduces the initial physical radius from $10^{-31}$ to $10^{-32}$. It keeps the other checks and the target duration. The `retain` command can copy successful original blocks into the new plan. Lean checks the change of limit at the joins. Both long calculations remain open.

## Faster interval tests

For lengths `10`, `100`, `1000` and `10000`, add `--symmetric` to `sjsu.py prepare` for a **new plan**. The option works with all proposal methods. It keeps the original segment statements and the same endpoints. The fixed million-year schedule has a separate checker.

The [equivalence proof](../validated/README.md#equivalent-interval-tests) allows Lean to reuse symmetric matrix entries and skip digits known to be zero. The driver rewrites the interval tests back to the original rules before exporting each proof. The number of compiler assumptions is unchanged.

With the C-enabled engine above, try both proposal methods and the new arithmetic on a mixed example of 1.5 years each way.

```sh
python3 -I test.py --engine "$work/fast" --million-years 100 --symmetric
python3 -I bench/symmetric.py
python3 -I bench/budget.py --million-years 100 --method c-symmetric --workers 1024
```

For the same four settings, `--batched` includes these optimizations and also packs four coefficients at a time using [proved identities](../validated/SJSUFull/Batched/Equivalence.lean). Select one of `--batched` and `--symmetric`. Rebuild the engine and prepare a fresh plan when changing the driver. To use the [measured combination](bench/README.md#packing-four-coefficients), build with `--with-rust` and prepare with `--method c --batched`. The Rust and C/GMP code proposes data. The batched arithmetic is in Lean and can also check proposals generated entirely in Lean.

```sh
python3 -I test.py --engine "$work/rust" --million-years 1000 --batched
python3 -I bench/symmetric.py --batched
python3 -I allocation/estimate.py --million-years 1000 --method rust-batched --workers 4096
```

The [paired benchmark](bench/README.md#symmetric-interval-tests) uses identical input tables and proposals. `c-symmetric` is the calculator's name for a plan prepared with `--method c --symmetric`.

## Repeat the short timing comparison

[The benchmark starts](bench/cases.json) include proposed states from two late blocks for each of the 10-million-year and 100-million-year settings. None of the late states is assumed to belong to the exact solution. A comparison checks identical endpoints in both methods and verifies the same Lean segment theorem and compiler assumptions. The order alternates to reduce bias. The timings cover four short samples per design. They exclude the one-time build of the shared library.

```sh
python3 -I compare.py --engine "$work/fast" --cases bench/cases.json \
    --steps 128 --out "$work/timings.json"
```

The [initial measurements](../../../docs/explorations/sjsu-full-validated-integration.md#can-a-separate-generator-accelerate-a-lean-proof) saved 17.5% and 23.4% including generation. We then [compared complete 2,500-year blocks](bench/README.md#actual-checks-near-the-epoch) in both directions. The [calculator](bench/budget.py) can use either method or your own timings. Obtaining compatible starting values, failed checks and the final assembly have separate costs.
