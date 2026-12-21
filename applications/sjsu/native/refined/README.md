# Supplying high-precision weights for the ten-billion-year tests

The first pair of 2,500-year blocks passed with both readers. The faster one lets C/GMP propose the high-precision coefficients of the six gravitational weights. Lean still checks the Newtonian equations, the first variation, distance and inverse tests, endpoint errors and global comparison. The ten-billion-year theorem remains conditional.

## Why this helps

For the ordinary [batched test](../bench/README.md#packing-four-coefficients) at ten billion years, Lean discards two fields for each edge and constructs high-precision polynomials from the positions. Computing the weights takes a substantial fraction of the work.

[The new proposer](weights.c) uses those fields for the high and low parts of one coefficient at 192 fractional bits. The low part is the unsigned remainder modulo $2^{160}$, including for negative coefficients. The [Lean reader](../../validated/SJSUFull/Refined/Reader.lean) adds the two decoded parts and computes each squared distance directly from the positions. The other fields have their original meanings. The new stream is larger. In a separate observation during the forward run, one 10,000-step proposal occupied about 0.96 GB of temporary space. The timing record stores the proposal digest.

[The Lean proof](../../validated/SJSUFull/Refined/Result.lean) identifies the test on these inputs with the original interval condition on the reconstructed jet. It proves the same physical conclusion for any accepted pair of paths. It assumes no identity between what the two readers propose. In particular, the intermediate segment predicates differ. The region, central orbit, canonical cube, joint equations and separation statements agree. The radius is $10^{-34}$, and the time is the actual number of accepted quarters divided by four.

The implication uses the standard Lean axioms. A completed numerical proof additionally uses one `native_decide` assumption per piece. The compiled reader consists of Lean code linked with the usual Lean checker. The Rust and C/GMP executables write the input in a separate process. Their arithmetic adds no axiom.

## Matched measurement

Both variants used Rust for the first variation and C/GMP for the rest of the proposal. We checked the same [forward](../bench/10000-F.hex) and [backward](../bench/10000-B.hex) endpoints and the same physical conclusions. Each final proof has the standard axioms and exactly two compiled decisions. [The timing record](timings.json) includes the one-time join for each proof.

| Method | Forward, CPU s | Backward, CPU s | Mean generator, CPU s | Mean Lean, CPU s | Mean total per block, CPU s |
|---|---:|---:|---:|---:|---:|
| Batched arithmetic, weights computed in Lean | 347.45 | 311.21 | 17.88 | 311.45 | 329.33 |
| Batched arithmetic, weights proposed by C/GMP | 267.41 | 287.77 | 28.03 | 249.56 | 277.59 |

Proposals cost an extra 10.15 CPU seconds per block. Lean saved 61.89 seconds. The net saving was **15.71%** on this pair. One interrupted attempt was repeated. Only completed proofs enter the figures. The two joins cost 7.79 and 6.69 CPU seconds, respectively, and are excluded from the per-block means.

At these rates, 8 million numerical jobs would take **731,840** or **616,860 CPU-hours** respectively. With 4,096 workers at 70% of measured speed the latter is about **215 wall hours**. The [earlier series](../bench/README.md#matched-trials-at-four-durations) timed a separate pair of batched proofs. Timing variation is substantial. Only the first 2,500 years each way were checked here. These projections exclude the pilot, checkpoint construction, retries, transfers, joins, queues and final audit.

```sh
python3 -I allocation/estimate.py --million-years 10000 --method rust-refined --workers 4096
```

## Reproduce the comparison

Follow the [build instructions](../README.md#start-with-a-short-test) first. Use a fresh absolute scratch directory outside the repository. In `applications/sjsu/native` run

```sh
python3 -I refined/benchmark.py
python3 -I sjsu.py build --engine "$work/base" --with-rust --with-refined
python3 -I refined/test.py --engine "$work/base"
```

The first command reads the saved timings and checks the fingerprints of the generated Lean proof sources. The last checks two quarter years each way with four compiled decisions. It also checks for rejection of deliberately modified coefficients, truncated input and surplus input. To use C/GMP without Rust in this short test, replace `--with-rust` with `--with-c`. Both builds passed. The following timing run **requires Rust** and runs four full blocks plus both joins. Budget about 20 CPU minutes, with a few gigabytes of free memory and local scratch per active job.

```sh
python3 -I refined/benchmark.py --engine "$work/base" --out "$work/timing"
```

The two variants alternate order across directions. Use a fresh output directory to time a new run. Reusing the directory resumes existing proofs. For different input tables select `--method c --refined` in the [usual driver](../README.md#prepare-a-longer-run). This option already uses batched arithmetic and is exclusive with `--batched` and `--symmetric`.

```sh
python3 -I sjsu.py prepare --engine "$work/base" --out "$work/plan" \
    --million-years 10000 --pieces "$pieces" --method c --refined \
    --forward "$work/forward.bin" --backward "$work/backward.bin"
python3 -I sjsu.py show --out "$work/plan"
```

Set `pieces` to the number of 2,500-year blocks **per direction** in the supplied tables. A complete ten-billion-year pair would need four million blocks on each side. No such input is supplied or assumed to pass. Use the same build and shared paths for all workers, and node-local temporary storage for the proposal files.
