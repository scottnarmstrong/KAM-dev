# Optional Rust proposal code

Jaume suggested trying a faster external producer. C and GMP generate the center trajectory and its proposed force derivatives. [A Rust function](variation.rs) can now generate the variation coefficients inside the same **separate process**. Its [C interface](bridge.c) copies results back to GMP only after a successful step. A coefficient outside the fast path's range triggers the GMP recurrence with its original inputs.

The producer writes the existing proposal format. The [Lean test](../../validated/SJSUFull/Feed/Scan.lean) reads that data, checks the local estimates and requires the prescribed endpoints within the proved tolerances. The Rust object is linked only to the executables `emit` and `march`. It never enters Lean's shared library. One compiled decision per proof block remains in the audit. Performance testing of a producer supplies no premise for the theorem.

## Build and test

Start with the [native guide](../README.md#start-with-a-short-test). Use Linux, a C11 compiler supporting 128-bit integers, GMP development headers and a Rust compiler with the 2021 edition. No Cargo packages are needed. The test machine used `rustc 1.97.1`. Set `CC`, `RUSTC`, `GMP_CFLAGS` and `GMP_LIBS` when needed. The ordinary driver has no Rust requirement.

From `applications/sjsu/native`, choose new scratch directories outside the checkout.

```sh
python3 -I sjsu.py build --engine "$work/rust" --with-rust
python3 -I test.py --engine "$work/rust" --million-years 100 --symmetric
python3 -I checkpoints/tools.py --out "$work/rust-tools" --with-rust
python3 -I checkpoints/test.py --engine "$work/rust" --tools "$work/rust-tools"
```

The proof engine and the checkpoint tools have independent build switches. `--with-rust` includes C/GMP. To use external hints, prepare the proof plan with this engine and `--method c`. The plan's `show` command reports `external_generator`. The engine includes source and executable digests in its identity. The same applies to the endpoint generator used for [checkpoint preparation](../checkpoints/README.md). Changing either build during a run invalidates its saved identity.

## What was measured?

**Complete billion-year comparison.** On the first 2,500 years each way, Rust saved 25.4% of proposal time. Across the two full blocks, mean CPU time was 0.48% higher with Rust. See the [common Lean checker, CPU times and late samples](../bench/README.md#one-billion-years-with-rust). The change in generation time alone corresponds to about 2.4% of the total at a fixed checker speed.

Two earlier experiments cover the shorter designs.

**Does the new generator produce the same data faster?** We compared C/GMP with the hybrid on [eight saved starts](../bench/cases.json), including late samples. The test generates 128 quarter-year steps per start and alternates the order over four passes. Each pass compares the full output bytes and every endpoint integer. Both also have a full-degree retry test of four steps per start. In a separate [boundary test](test.c) the 47 supported degrees and signed size limits exercise both successful steps and GMP fallback.

| Settings | Distinct steps | Passes | Bytes compared, including repeats | C/GMP CPU s | With Rust CPU s | Proposal time saved |
|---|---:|---:|---:|---:|---:|---:|
| 10 million years | 512 | 4 | 145,824,976 | 4.1924 | 3.2356 | 22.8% |
| 100 million years | 512 | 4 | 159,443,776 | 4.5191 | 3.4277 | 24.2% |

The [record](results.json) times `emit` alone. The retry and boundary tests are excluded. The initial prototype saved 23.3% and 28.1% on these same starts. Timing varies on a shared machine. These percentages apply only to generating proposals. Lean takes most of the time in the [complete checks](../bench/README.md#symmetric-interval-tests).

**Do complete proposal files match what Lean already accepted?** The [second experiment](blocks.py) compares SHA-256 digests with the input to each of four completed 2,500-year block proofs at the epoch. It has no reason to trust the producer. The proofs already checked the data. A fresh proof still runs the complete test. The [four files](blocks.json) matched. Producing them took 31.251 CPU seconds for the pair at the 10-million-year settings and 39.022 seconds for the pair at the 100-million-year settings. We separately checked small mixed Lean proofs using this producer.

To inspect both saved sets of numbers, run the first two commands below. The third command compiles both producers and repeats the short tests. The fourth regenerates the four large files, one at a time, in local scratch. None repeats the Lean checks.

```sh
python3 -I rust/check.py
python3 -I rust/blocks.py
python3 -I rust/check.py --out "$work/short-comparison.json"
python3 -I rust/blocks.py --engine "$work/rust" --out "$work/proposal-blocks.json"
```

The [paired block comparison](../bench/README.md#packing-four-coefficients) measures the additional effect of changing Lean's polynomial encoding while using this same generator. The calculator calls that combination `rust-batched`.

## Arithmetic

Each input coefficient has magnitude below $2^{100}$ on the fast path. Split a signed integer into an unsigned low 64-bit part and a signed high part. Accumulate products of the low parts, mixed products, high products and carries separately. A coefficient uses at most $6\cdot47$ products. After multiplication by the rounded recurrence gain, an arithmetic shift by 206 bits gives the candidate coefficient. A second size check guards each new value before it enters later products. The final state is computed at a quarter of a year by integer shifts. This code is a proposal algorithm. The mathematical guarantee comes from the independently proved [soundness of the acceptance test](../../validated/SJSUFull/Feed/Sound.lean).
