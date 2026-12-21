# How much cluster time could SJSU take?

The estimator covers the independent proof jobs in **both time directions**. Each block contains 10,000 quarter-year steps. A successful proof uses the standard Lean axioms plus one compiler assumption per block. The C/GMP program, optionally accelerated by [Rust](../rust/README.md), supplies candidate coefficients. The Lean program decides whether they pass the mathematical tests.

## Estimate a run

From `applications/sjsu/native`, run the following with Python 3.10 or later. These commands do no integrations and submit no jobs.

```sh
python3 -I bench/blocks.py
python3 -I bench/billion.py
python3 -I bench/late.py
python3 -I bench/test.py
python3 -I bench/budget.py --million-years 10 --method c --workers 256
python3 -I bench/budget.py --million-years 100 --method c --workers 1024 --capacity 1000
python3 -I bench/budget.py --million-years 1000 --method direct --workers 4096 --json
python3 -I bench/budget.py --million-years 10000 --method c --workers 1024
```

[The calculator](budget.py) multiplies the observed mean by the number of blocks. Choose `--seconds-per-block` to replace it with a site measurement or a conservative allowance. The ten-billion-year entry also uses a short test near the epoch. All long estimates assume sufficient memory and successful checks. None establishes stability.

The wall time follows the sequence of arrays emitted by [slurm.py](../slurm.py). Pass the same `--group`, `--throttle` and `--capacity` values to both programs. The calculator defaults the throttle to the number of workers. The submission generator defaults to 256, so set it explicitly on larger allocations. The model assumes equal block times at a common fraction of the measured per-core speed, 70% by default. Change this with `--efficiency`.

For example, the 100-million-year plan has 80,000 block checks. With 1,024 workers, a throttle of 1,024 and a capacity of 1,000, each of 80 arrays runs in one wave. If the site limits arrays to 512 and each task handles one block, the same work takes 157 waves. The later stages are counted separately. The arrays cannot hide time spent waiting for the slowest task of a previous array.

The measured block CPU includes starting Lean and, for C proposals, writing, loading and decoding the hint. The estimates exclude checkpoint generation and correction, the engine build, additional setup and filesystem overhead, contention, retries, queues, Lean joins and the final audit. In particular a failed C proposal under `--method auto` incurs costs for both attempts. The number of passes needed by the [checkpoint solver](../checkpoints/README.md) at full scale is unknown.

## Actual checks near the epoch

| Settings | Blocks timed | Lean only (s/block) | C/GMP + Lean (s/block) | CPU saved |
|---:|---:|---:|---:|---:|
| 10 million years | 2 | 343.5 | 233.9 | 31.9% |
| 100 million years | 4 | 381.8 | 257.9 | 32.4% |
| 1 billion years | 2 | 366.2 | 261.1 | 28.7% |
| 10 billion years | 2 | 511.0 | 435.4 | 14.8% |

| Target each way | Blocks | Lean only, CPU h | With C/GMP, CPU h | 256 cores with C | 1,024 cores with C |
|---|---:|---:|---:|---:|---:|
| 10 million years | 8,000 | 763 | 520 | 3 h | 0.74 h |
| 100 million years | 80,000 | 8,485 | 5,732 | 32.8 h | 8.2 h |
| 1 billion years | 800,000 | 81,373 | 58,019 | 13.8 d | 82.9 h |
| 10 billion years | 8,000,000 | 1,135,628 | 967,657 | 230.4 d | 57.6 d |

These timings come from a shared machine with an AMD Ryzen 7 7700 and one thread per job. They are small samples. The C and direct tests were taken in separate runs. Each pair used the same prescribed checkpoints, proof inputs, libraries and toolchain. We compared the Lean segment statements, complete joined sources and all printed axiom reports. The C column includes proposal generation. The [data](blocks.json) record those CPU times and the separately measured joins. The short trials on [later proposed states](cases.json) test different local conditions. They do not prove the orbit from the epoch reaches any of those states.

During the four full C-assisted jobs at the 100-million-year settings the proposal occupied 781–783 MB per worker. The largest observed scratch footprint for a block was about 2.35 GB. The largest block process measured about 2.7 GiB of resident memory. These are observations, with scratch sampled once per second. Allocate headroom, use node-local scratch, and measure at your site. The last join at a large horizon will have a much longer list of assumptions.

## Symmetric interval tests

The [equivalent arithmetic](../../validated/README.md#equivalent-interval-tests) is optional. The paired test uses C/GMP proposals on **the first 2,500-year block each way** for each setting. It alternates which test runs first, then checks the input tables, serialized proposals, Lean segment statements, final proof source and entire axiom reports for equality. It measures generator CPU time and Lean CPU time, including startup, separately. The table sums these two components. It excludes the final join.

| Settings | Original CPU s/block | Symmetric CPU s/block | Saving in this pair | Projected symmetric CPU h both ways |
|---|---:|---:|---:|---:|
| 10 million years | 248.67 | 213.38 | 14.2% | 474 |
| 100 million years | 284.30 | 243.98 | 14.2% | 5,422 |

The [saved comparisons](symmetric.json) include both pairs of timings. The baseline was timed again. Speeds varied on this shared machine and the earlier 100-million-year estimate used two blocks per direction. Compare within each pair. The two samples provide no measurements of late times, retries, or many-node performance. The next comparison uses the symmetric test for all three billion-year trials. The ten-billion-year timing above still uses the original arithmetic.

From `applications/sjsu/native`, these commands read the saved records without running Lean.

```sh
python3 -I bench/symmetric.py
python3 -I bench/budget.py --million-years 10 --method c-symmetric --workers 256
python3 -I bench/budget.py --million-years 100 --method c-symmetric --workers 1024
```

To repeat a comparison on your site, build a [C-enabled engine](../README.md#optional-cgmp-proposals) and choose a new scratch directory. The following command runs **four actual block proofs** and both joins. For the other design, use `--run 10`.

```sh
python3 -I bench/symmetric.py --engine "$work/fast" --out "$work/paired" --run 100
```

## One billion years with Rust

**How much does Rust save?** Replacing just the variation recurrence in the C/GMP generator cut proposal CPU time by **25.4%**. The rest of the block runs the same Lean checker. The generation saving amounts to about **2.4% of block time** if the common Lean work takes the same time. The raw comparison was a near tie, with Rust **0.48% slower**. The difference between timings for identical Lean work exceeded the measured saving in generation time.

The [complete measurements](billion.json) cover only the **first 2,500 years each way**. Each trial used the same two boundary tables, compiler, Lean shared library and symmetric residual tests. The order was Rust forward and backward, C backward and forward, then direct Lean forward and backward. The C and Rust arms had matching SHA-256 digests for every proposed coefficient file and Lean source. All three methods produced the same six joined statements and the same reports of axioms, including two compiled decisions for this short interval. The physical radius here is $10^{-31}$.

| Method | Proposal s/block | Lean s/block | Total CPU s/block | Final join, CPU s | Projected CPU h both ways |
|---|---:|---:|---:|---:|---:|
| Lean throughout | Included in Lean | 320.15 | 320.15 | 9.50 | 71,145 |
| C/GMP + Lean | 22.52 | 210.68 | 233.20 | 9.22 | 51,823 |
| C/GMP with Rust + Lean | 16.81 | 217.51 | 234.32 | 8.62 | 52,071 |

Compared with Lean throughout, using the Rust-assisted generator saved **26.8%** on these two blocks. The difference between the generators is much smaller. Rust saved **5.71 CPU seconds** per block in proposal work, while the subsequent identical Lean computations took 6.83 seconds longer per block in that run. With the common Lean duration fixed at the pooled mean of 214.10 seconds, the 5.71 seconds saved would be **1,269 CPU-hours across 800,000 blocks**. That is a calculation with one factor held fixed. The two measured totals are in the table.

The forward block took 233.36 CPU seconds with C and 235.40 with Rust. The backward block took 233.05 and 233.24 respectively. The earlier 58,019-hour C estimate used the original arithmetic. The new comparison measures both generators with the same symmetric formulas. A change between those experiments cannot be attributed solely to Rust.

### Four later starting states

The [input data](late-inputs.json) come from an exploratory forward orbit. We chose the initial basis on samples through +300 million years. We kept it fixed for 3,480 more samples spaced 25,000 years apart through +387 million. Among those later samples the largest absolute row sum of the frame was 3.81 at +372,225,000 years. The inverse reached 3.76 billion at +381,950,000 years. The respective limits are 6 and 11 billion. These are floating-point diagnostics. In the pilot's original basis, the maximum scaled defect in preservation of the symplectic form grew from 0.0324 through 300 million years to 0.0486 through 387 million. Those values give no bound on trajectory error.

We chose those two extrema and both ends of the interval. Each [local experiment](late.json) uses the proposed state as an exact dyadic input, with **256 steps covering 64 years**. The proof checks a segment from that input. There is no proof connecting it to the epoch or to any other sample.

Each pair of producers returned the same bytes and all 156 endpoint integers. Across four passes in alternating order, mean proposal CPU time for the four segments together fell from 2.296 to 1.768 seconds, a saving of 23.0%. Since the inputs were identical, we ran the assisted proof once per site. It took 26.12 CPU seconds in total. Holding this time fixed, Rust saved 1.9% over C. Direct Lean took 39.62 seconds. Both methods proved the same segment at each site with the same axiom report. These short measurements include startup and are excluded from the full-block projections.

### What changes in checkpoint preparation?

The [checkpoint benchmark](march.py) times the separate endpoint producer on the same four starts. Each trial covers 256 steps. In one group the initial frame is the scaled identity used to estimate the local derivative. In the other group we use the fitted frame. Each group has four passes with the order of the two executables reversed on alternate runs. The [saved results](march.json) require identical endpoints and agreement with the late proof targets in the second group.

| Method | Derivative sweep, s/block | Each correction, s/block | CPU h for one derivative sweep and three corrections | CPU h with proof blocks at common Lean speed |
|---|---:|---:|---:|---:|
| C/GMP | 17.28 | 17.86 | 15,749 | 68,331 |
| C/GMP with Rust | 12.94 | 12.89 | 11,472 | 62,784 |

These are **scenarios**, scaled to 10,000 steps per block and 800,000 blocks across both directions. The last column uses the pooled 214.10 seconds for Lean and the measured cost of generating proof inputs. In this example Rust would save about 5,546 CPU-hours (8.1%) across the proposals and proof blocks. The pass count and convergence remain unknown. The pilot, fitting, serial merging of corrections, retries, extra I/O, proof joins and final audit cost extra.

Use `python3 -I bench/march.py --passes 3` to inspect this scenario or change the correction count. Add `--out "$work/march.json"` to build both producers and repeat the short timings. This program generates proposed checkpoints only.

### Reproduce the comparison

With the prerequisites in the [Rust guide](../rust/README.md), choose fresh scratch space outside KAM-dev. The commands below run the actual proofs. The first benchmark has six complete blocks and three joins. The second runs the short local tests. Allow roughly half an hour or more on one CPU.

```sh
python3 -I sjsu.py build --engine "$work/c" --with-c
python3 -I sjsu.py build --engine "$work/rust" --with-rust
python3 -I bench/billion.py --c-engine "$work/c" --rust-engine "$work/rust" --out "$work/trial"
python3 -I bench/late.py --c-engine "$work/c" --rust-engine "$work/rust" --out "$work/late.json"
```

The [full-block benchmark](billion.py) checks for existing proofs on restart. The [local benchmark](late.py) requires a fresh output file. Invoking either program without options reads the checked-in timing records. For a cluster estimate without array limits use [one allocation](../allocation/README.md) with `--method rust-symmetric`. On the actual proof plan use the Rust-enabled engine, `--method c` and `--symmetric`. The estimator names distinguish calibration data.

## Packing four coefficients

We changed the arithmetic within the part Lean checks. A [packing identity](../../validated/SJSUFull/Batched/Laws.lean) lets the checker combine four coefficients at once, shift an absolute value and restore its sign, and skip zero tails. Lean proves [equality of the Boolean tests](../../validated/SJSUFull/Batched/Equivalence.lean) for all inputs.

The [paired measurements](batched.json) used the same Rust/C generator and the first block each way at the one-billion-year settings, with physical radius $10^{-31}$. We ran the symmetric test first going forward and the batched test first going backward. The proposal digests, endpoints, segment statements, final proof source and lists of assumptions matched. Both joins were checked and took 5.09 and 4.19 CPU seconds respectively. The table excludes the joins.

| Arithmetic in Lean | Mean proposal CPU s | Mean Lean CPU s | Mean total CPU s per 2,500 years | Projected CPU h for 800,000 blocks |
|---|---:|---:|---:|---:|
| Symmetric | 15.20 | 190.93 | 206.13 | 45,806 |
| Batched | 15.13 | 149.75 | 164.87 | 36,638 |

**The saving in this pair was 20.0%.** The earlier symmetric run at 234.32 seconds shows how much the timings can vary. The two batched results were 164.30 and 165.44 seconds. Estimates from these two blocks assume the same cost and success throughout the interval. Including the [three-correction scenario](#what-changes-in-checkpoint-preparation) adds about 11,472 CPU-hours for endpoint preparation, bringing the two stages to about 48,110 CPU-hours. This leaves out the pilot, fitting, serial merges, transfers, retries, proof joins and final audit. Neither the correction count nor the parallel speed has been validated at scale. There is no charge here for a quadratic chart.

### Matched trials at four durations

Each row uses the first 2,500 years in each direction and the same Rust/C proposals for both Lean checks. Each comparison verifies the six conclusions, proposal digests and complete lists of assumptions. Every two-sided result uses exactly two compiled decisions. Both timings include generation. The projections count successful blocks in **both** directions and omit joins.

| Years each way | Radius | Symmetric CPU s/block | Batched CPU s/block | Saving | Batched CPU h | Wall h at 4,096 workers |
|---|---:|---:|---:|---:|---:|---:|
| 10 million | $10^{-25}$ | 198.17 | 151.16 | 23.7% | 336 | 0.12 |
| 100 million | $10^{-28}$ | 226.60 | 165.94 | 26.8% | 3,687 | 1.32 |
| 1 billion | $10^{-31}$ | 206.13 | 164.87 | 20.0% | 36,638 | 12.82 |
| 10 billion | $10^{-34}$ | 356.16 | 331.05 | 7.0% | 735,666 | 256.69 |

The [allocation calculation](../allocation/estimate.py) assigns one job per block and assumes 70% of the measured speed. Its busiest ranks execute 2, 20, 196 or 1,954 jobs respectively. The 10-billion-year design uses tighter tests for the force. Its two batched proofs took 314.26 and 347.84 seconds, with a separate 3.71-second join. A small difference in timings between two settings can reflect machine load. The only durations proved in these comparisons are the first 2,500 years each way.

From the parent directory, use an engine built with `--with-rust`. Select `--method c --batched` when preparing a plan. The first two commands only read saved numbers. The last command checks four complete blocks and two joins.

```sh
python3 -I bench/symmetric.py --batched
python3 -I allocation/estimate.py --million-years 1000 --method rust-batched --workers 4096
python3 -I bench/symmetric.py --batched --engine "$work/rust" --out "$work/grouped" --run 1000
```

### Supplying higher precision weights

For ten billion years, a [further comparison](../refined/README.md) moves one more proposal calculation to C/GMP. It has its own measurement and explicit options. The estimates above continue to use the same batched arithmetic and proposal method across all four settings.

## Repeat a small calibration

[Build the engine with C support](../README.md#optional-cgmp-proposals) and assign `work` to a new scratch directory outside the checkout. The following **runs real proof jobs** and can take tens of minutes.

```sh
python3 -I bench/blocks.py --engine "$work/fast" --out "$work/timings" --run 100
```

The `--run` argument selects the test settings in millions of years. This benchmark uses only the first two blocks per direction for 100 and only the first block per direction for 10, 1000 and 10000. Each `.hex` file in this directory has one [binary checkpoint](../README.md#checkpoint-format) written as lowercase hexadecimal per line. The final row is the prescribed target.

[The benchmark](blocks.py) executes both methods and alternates their order between forward and backward jobs. It checks all completed records, rejoins the proofs in each direction and writes `results-100.json`. Interrupted runs can reuse completed jobs on the same engine and checkout. To measure a second time, use fresh scratch.

## Try selected blocks first

On the cluster, prepare a [proof plan](../README.md#prepare-a-longer-run) and set `run` to that directory. The [sample selector](sample.py) generates one small Slurm array using the existing plan. Its first and last pieces are always included in each direction. For a plan with at least four pieces per direction, the following commands test eight pieces. The last line **submits** the sample. Supply your site's account, memory and time requests as arguments to that line.

```sh
python3 -I bench/test_sample.py
python3 -I bench/sample.py --out "$run" --per-side 4 > "$work/sample.sh"
bash "$work/sample.sh"
```

Once that array succeeds, check the selected proof records and look at the observed CPU times.

```sh
python3 -I bench/sample.py --out "$run" --per-side 4 --audit
```

To target difficult joins as well, save an entire [row diagnostic](../checkpoints/README.md#inspect-the-data) as JSON for each direction. Add `--rows "$work/F.json" --rows "$work/B.json"` to **both** invocations of `sample.py`. This includes the pieces on either side of the largest observed frame and proposed inverse row sums at the saved checkpoints. The selector checks the table and engine digests. The extra positions may overlap the regular sample. Omit `--rows` on a million-year plan with embedded tables. We tested the selection logic on simulated arrays and audited a real two-block plan near the epoch. Late blocks still require a cluster test.

The full proof reuses successful sample jobs on the same plan. A failed sample is a reason to inspect the first failing step before starting the full array. If the checkpoints or program change, prepare a new plan. A passing sample gives individual segment proofs. The trajectory from the epoch still needs a complete sequence of proofs and joins.

## Cost of preparing checkpoints

[preparation.py](preparation.py) models the [checkpoint solver](../checkpoints/README.md) for **one direction** at a time. Give it the number of missing blocks, the serial pilot speed in CPU microseconds per model year and the CPU seconds to march one block. The correction passes first need the local derivative, so the example below models four evaluations per block. In practice the number of passes is unknown. A failed correction may require a new starting basis.

```sh
python3 -I bench/preparation.py --blocks 790 --seconds 18 --pilot-us 110 \
    --passes 3 --workers 256 --group 1 --capacity 1000 --throttle 256
```

Under **these assumptions** a 790-block continuation costs 3.95 CPU hours in serial. The parallel scenario spends about 15.86 CPU hours including the pilot, for about 12 minutes of elapsed computation at 70% speed on 256 workers. It assumes equal job times, three corrections and all passes succeeding. It excludes queues, fitting, the merges between passes, job startup, data transfer and the Lean replay.

For a new 100-million-year run, set `--blocks 40000` for each direction. At the example speed the pilot alone would need 3.06 CPU hours per direction. The two directions can run concurrently if you allocate separate workers to each. Neither the pilot nor the correction passes prove any statement about the orbit.

## Lean assembly with many compiled assumptions

How expensive is it to combine large dependency lists and print the final reports? [The benchmark](joins.py) proves natural-number inequalities `i < i+1` by `native_decide` and joins them by transitivity. It uses two equal halves, groups of at most 16 children and the same immediate public interface import method as the proof driver. Each leaf file holds 250 independent decisions. The last join prints `#print axioms` on the conclusion and five aliases. The parser checks every expected private compiler name exactly once in each report.

| Decisions | Modules | Final Lean job, CPU s | Check final log, CPU s | Peak final Lean RSS, KiB | Final report, bytes |
|---:|---:|---:|---:|---:|---:|
| 8,000 | 35 | 1.53 | 0.12 | 313,212 | 5,513,710 |
| 80,000 | 343 | 12.93 | 1.46 | 425,876 | 55,613,710 |

The [two records](joins.json) give the final jobs on Linux with Lean 4.35.0. CPU times and resident sizes are per process. The columns for checking the log count the name parser only. The final job imports two modules and includes the time to write its interface and print six lists. The table excludes the earlier jobs, which generated and joined all the inputs.

These sizes match the number of linear orbit decisions planned for 10 million and 100 million years. The arithmetic, declarations, names, number of modules and imported libraries differ. The measurements say nothing about the time to check one orbit block, total filesystem load or whether the orbit tests will pass. The 800,000-decision billion-year join remains untested.

Run from `applications/sjsu/native` on Linux. Use a fresh path for each run. The first command checks the published root sources and report hashes and exercises the parser on malformed inputs. The last command reconstructs every source and dependency log in the new run.

```sh
python3 -I bench/test_joins.py
python3 -I bench/joins.py --count 128 --batch 32 --out "$work/small-joins.json"
python3 -I bench/test_joins.py "$work/small-joins.json"
```

For the larger measurements use `--count 8000 --batch 250` or `--count 80000 --batch 250`. Allow several minutes for the latter. Only the synthetic leaf modules disable asynchronous elaboration to keep many independent evaluations in one file within the thread budget. The driver uses one Lean thread, writes temporary modules under the system scratch directory and discards them after checking. The JSON file retains their digests and timings.
