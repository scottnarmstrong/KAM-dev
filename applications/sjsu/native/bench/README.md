# How much cluster time could SJSU take?

The estimator covers the independent proof jobs in **both time directions**. Each block contains 10,000 quarter-year steps. A successful proof uses the standard Lean axioms plus one compiler assumption per block. The C/GMP program only supplies candidate coefficients. The Lean program decides whether they pass the mathematical tests.

## Estimate a run

From `applications/sjsu/native`, run the following with Python 3.10 or later. These commands do no integrations and submit no jobs.

```sh
python3 -I bench/blocks.py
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

The [saved comparisons](symmetric.json) include both pairs of timings. The baseline was timed again. Speeds varied on this shared machine and the earlier 100-million-year estimate used two blocks per direction. Compare within each pair. The two samples provide no measurements of late times, retries, or many-node performance. The billion-year and ten-billion-year tests have an equivalence proof but no full-block timing here.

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
