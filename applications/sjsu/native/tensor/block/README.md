# A two-sided quadratic proof through 2,500 years

[The Lean theorem](Result.lean.in) covers **2,500 years forward and 2,500 years backward** in the planar four-body model. It includes a physical initial cube of half-width $10^{-21}$ about the specified center. It uses the [tight billion-year bounds](../../quadratic/README.md#four-designs). The interval is exactly 10,000 quarter years in each direction.

Each numerical job proves a segment of 500 quarter years. The 39 joins include the final meeting at the epoch. Each of the six conclusions has [the same assumptions](assumptions.txt), the three standard Lean axioms and 40 compiled decisions. The [compact record](records.json) lists endpoints, proposals, source and report digests, timing and size. Rust, C and C++ only propose inputs. As in the [other native proofs](../../README.md), the compiler and runtime are part of the trust base.

## What was difficult

One quadratic chart has $12\cdot78=936$ independent entries. It must remain small while tracking the second variation of the flow. Starting the forward calculation with a zero chart led to an estimated norm above 1,500 on this interval. The test allows $1/2$. Adjusting the initial chart and frame together made the difference.

* **Forward.** Fit one initial chart over the interval, rescale all 12 columns by $29/32$ and each chart column by the corresponding product, then round. Start from [these 936 integers](forward.txt). Each job gives the starting value for the next job.
* **Backward.** Scale the first three frame columns by $27/32$ and the remaining nine by $23/32$. This gives extra room where the chart was largest. Compute 20 independent [response maps](../CLUSTER.md), sample every 25 quarters and fit the chart using 401 samples including the epoch. Prescribe all 21 endpoints before running the proof jobs. This tests the same join problem that arises when many workers check different parts of a long path.

The backward fit gave a maximum chart norm of 0.3635 at the prescribed boundaries. Applying each saved response to the actual initial chart of its piece gave a peak of 0.456635 at quarter 2,575 among the 400 mapped samples. The script prints both figures when it regenerates the backward table. Samples can miss a sizeable maximum. The proof checks the bounds on **every closed quarter-year interval**, including both ends.

At each prescribed backward join the proposed state and frame agreed exactly with those obtained by advancing one piece. The chart entries differed by at most **15,527 units of $2^{-96}$**, less than $3.45\cdot10^{-12}$ of the allowance of $2^{52}$ units. Lean checks the discrepancy against the allowance. The sharper measured value is a diagnostic from a repeat of the proposal calculation.

## Reproduce the result

Build the [quadratic runtime](../README.md#replay-the-example) with Rust enabled. Use the same `work` directory and run these commands from `applications/sjsu/native`. With no flags the script checks the structure of the stored data, theorem text and assumption report. This takes no numerical proof time.

```sh
python3 -I tensor/block.py
```

The next command regenerates the backward table, reruns the numerical checks, checks all joins and compares the sources, endpoints and proposal hashes with the record. Choose a fresh directory for an independent replay. Omit `--fresh` to resume under the same runtime. Add `--compare` to recompute the diagnostic differences as a separate pass.

```sh
python3 -I tensor/block.py --runtime "$work/quadratic" --out "$work/block" --fresh --replay
```

The original proofs used an earlier build of the C++ proposer. The current version also produces response maps. Regeneration of the 20 backward proposals with the updated executable gave identical polynomial streams and endpoint digests. The proof checks the actual streams supplied. The stored hashes allow another run to detect a difference.

## CPU cost

Measured CPU seconds for the 40 numerical proofs and their joins were as follows.

| Operation | CPU seconds |
|---|---:|
| Rust/C first-order proposals | 37.54 |
| C++/GMP quadratic proposals | 636.52 |
| Compiled Lean verification | 3,259.93 |
| 39 joins, including the two-sided result | 68.95 |

Generating the 20 backward response maps separately took 339.25 CPU seconds, including 19.87 seconds for first-order proposals. This excludes the serial fit. The 79 public `.olean` files occupied 10,513,656 bytes in this run.

If the same cost per quarter held, and we generated maps in **both** directions, the estimates would be as follows.

| Years each way | CPU hours for proof jobs | Additional CPU hours for maps | Compiled decisions |
|---:|---:|---:|---:|
| 10 million | 4,371 | 754 | 160,000 |
| 100 million | 43,711 | 7,539 | 1,600,000 |
| 1 billion | 437,110 | 75,389 | 16,000,000 |
| 10 billion | 4,371,099 | 753,889 | 160,000,000 |

Only the billion-year **settings** were measured, and only through ±2,500 years. All four estimates assume the same 500-quarter job size, polynomial orders and acceptance rate. None includes first-order checkpoints, serial fits, proof joins, retries, storage operations or final audit. In particular, the ten-billion-year quadratic design uses a different scalar comparison and initial radius. No such long chart or full trace has been established.

At a billion years, even copying the measured proof storage per year would give about **4.2 TB** of public proof objects alone. Larger jobs may reduce the number of files and imports. Their memory cost and the behavior of very large joins still need testing. For a smaller initial radius the [first-order estimates](../../bench/README.md#matched-trials-at-four-durations) are much lower.
