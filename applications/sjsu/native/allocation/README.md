# Running the proof inside an existing allocation

Use this option on a cluster where you can reserve a pool of workers and run multiple [Slurm job steps](https://slurm.schedmd.com/srun.html) inside it. The [array driver](../slurm.py) remains available. Both approaches call the same [proof jobs](../jobs.py) and use the same prepared plan. They can reuse one another's completed proofs for a plan prepared with the current driver. A plan prepared before this change will fail the driver hash check.

## Before reserving cores

Use [the build and preparation instructions](../README.md#prepare-a-longer-run) first. From `applications/sjsu/native`, set `run` to a prepared shared directory. Use a single checkout, engine and toolchain mounted at the same absolute paths on all nodes. Keep temporary files on fast node-local storage by setting `TMPDIR` for each task. A 100-million-year block in the initial tests used up to about 2.35 GB of scratch and 2.7 GiB of resident memory. Leave room for variability and measure the final joins separately.

```sh
python3 -I allocation/test.py
python3 -I allocation/estimate.py --million-years 100 --method c --workers 4096
python3 -I allocation/estimate.py --million-years 1000 --method rust-symmetric --workers 4096
python3 -I allocation/estimate.py --million-years 1000 --method rust-batched --workers 4096
python3 -I allocation/estimate.py --million-years 10000 --method rust-refined --workers 4096
python3 -I allocation/run.py script --out "$run" --workers 4096 --per-node 32 > "$work/steps.sh"
bash -n "$work/steps.sh"
```

The [two billion-year estimates](../bench/README.md#packing-four-coefficients) use different Lean arithmetic with the same Rust/C proposal algorithm. The [ten-billion-year comparison](../refined/README.md) supplies high-precision gravitational coefficients from C/GMP. The method name in the calculator selects timing data. It does not configure the engine or prepare the plan.

The last two commands print a shell script and check its syntax. Review it before running `bash "$work/steps.sh"` **inside an existing allocation**. The script requires `SLURM_JOB_ID`. It never calls `sbatch`. In this example the first stage needs 128 nodes with at least 32 suitable worker slots each. Omit `--per-node` if task placement comes from the allocation and site defaults.

The [billion-year calibration](../bench/README.md#one-billion-years-with-rust) has three options for the same symmetric test, `direct-symmetric`, `c-symmetric` and `rust-symmetric`. The last gives 196 waves on 4,096 workers and 49 on 16,384 workers. At 70% of measured speed, this is about 18.2 or 4.6 hours for the block stage. These projections omit setup, generation of the checkpoint tables, retries, extra I/O, load imbalance, joins and audit. All 800,000 blocks must still pass.

The launcher assigns one CPU to each task. Stage zero checks the independent blocks. Each rank starts at its rank number, then advances by the task count. For 80,000 blocks on 4,096 workers, the busiest ranks check 20 blocks. After each successful step, the next one starts with at most as many tasks as it has jobs. With fanout 16 the remaining stage sizes are 5,000, 314, 20, 2 and 1. Some slots can reuse a previous result. The final rank checks the orbit claims and audits the complete proof tree.

The [estimator](estimate.py) assumes every block passes at the same speed. It models these rounds without the array-size limit. At the original C-assisted mean of 257.94 CPU seconds per block, checking 80,000 blocks costs about 5,732 CPU hours. On 4,096 reserved workers at 70% of measured speed, the block stage would take about 2.05 hours or 8,385 allocated core-hours. An extra hour with idle cores still consumes allocation time. Reserve fewer workers for the later levels when possible. Checkpoints, queues, startup, data transfer, imbalance, retries, joins and audit cost extra. Use `--seconds-per-block` for a local measurement.

For the [paired Rust/C measurements with batched Lean arithmetic](../bench/README.md#matched-trials-at-four-durations), `--method rust-batched` selects the measured mean at each of the four durations. At the 100-million-year settings this projects to 3,687 CPU hours, or 1.32 hours on 4,096 workers under the same assumptions. A real request should allow for later stages and benchmark the site's CPUs.

## Splitting a run into shorter reservations

Stage bounds include both endpoints. Within one stage, `--start` includes the first job and `--stop` excludes the last. For the 80,000-block example, these commands print three scripts. The first two may run independently. Start the last only after both parts succeed.

```sh
python3 -I allocation/run.py script --out "$run" --workers 4096 \
    --first 0 --last 0 --start 0 --stop 40000 > "$work/first.sh"
python3 -I allocation/run.py script --out "$run" --workers 4096 \
    --first 0 --last 0 --start 40000 --stop 80000 > "$work/second.sh"
python3 -I allocation/run.py script --out "$run" --workers 512 --first 1 > "$work/joins.sh"
```

The commands use [`srun`](https://slurm.schedmd.com/srun.html) with `--kill-on-bad-exit=0 --wait=0`. A failed rank exits. Its peers can finish their assigned work. A nonzero step status stops the next level. Inspect the failed job and use `sjsu.py status` to find missing proofs. When retrying with unchanged data, rerun the same stage or select specific slots. Accepted results are verified and reused. A changed input table, checker, driver or compiler requires a new plan. See [diagnosing a rejection](../checkpoints/README.md) for numerical failures.

## Local checks and limits

The [test](test.py) verifies the partition, shell quoting, plan hash, rank count and wave estimates without submitting a job. To try the whole mechanism with Lean, use the following command with a C-enabled engine.

```sh
python3 -I allocation/test.py --engine "$work/fast"
```

A local shell function replaces `srun` and runs the ranks serially. It starts with a partial stage, checks a mixed direct and C-assisted example of 1.5 years each way and rechecks the completed run. This exercises the Lean proofs and repeated audit. Production Slurm behavior, aggregate filesystem throughput and large final joins still need testing at the intended site.

## Distribute the final audit

The original launcher runs the [serial audit](../jobs.py) on the last rank. For a large linear proof, [the alternative launcher](parallel_audit.py) can split that audit across the allocation. It uses exactly the same per-job checks. It does not change any Lean source, the required compiler decisions or the contents of a completed plan.

After preparing a shared plan directory `run`, the following commands generate a script for the whole run. Review the script and run it inside the allocation. Here the example allows 4,096 ranks for the proof and 256 for the audit to limit concurrent filesystem reads. Adjust these counts for the site.

```sh
python3 -I allocation/parallel_audit.py script --mode build \
    --out "$run" --reports "$work/audit-01" \
    --workers 4096 --per-node 32 --audit-workers 256 > "$work/distributed.sh"
bash -n "$work/distributed.sh"
```

* `--mode build` runs all proof levels through [the existing workers](run.py), then checks the two-sided conclusion and distributes the audit.
* `--mode finish` starts with the two-sided conclusion when both directions are complete.
* `--mode check`, the default, requires a completed plan. It creates no proof jobs. Each mode needs a **fresh** shared directory for `--reports`. A failed audit can be repeated with a new directory.
* Add `--regenerate` only when you want every external proposal regenerated and compared with its original digest. That adds a proposal pass. In all modes this is an audit of existing results. Independent proof replay requires a new plan and new Lean executions.

The first audit step pins the plan, source, root record and a fresh run identifier. Each worker verifies entire subtrees, including exact expected Lean statements, files, reports, assumption names, child digests and run metadata. A final rank compares the digests of the checked subtrees with those in the upper joins. It rechecks the input and application digests and requires complete coverage with exactly one compiled decision per leaf. A single child passed up a level is counted once. Inspect the final JSON summary and `complete.json`. The order of addition can change the last printed decimal of the CPU total. The audit needs trusted workers and a shared, immutable proof directory throughout the check. Reports are checksummed to catch accidental changes. They cannot authenticate a worker or detect arbitrary edits made after it has examined a file.

For 2,500-year blocks, fanout 16 and 256 audit workers, the [structural test](test_parallel_audit.py) gives the following counts. The total includes the final proof. The last column counts proof records checked by the final rank, which also reads the 256 worker summaries. Record counts do not measure throughput. In particular, the upper joins have long assumption lists and still need a sufficiently large node.

| Duration each way | Total records | Subtrees | Most records on one audit worker | Upper records |
|---|---:|---:|---:|---:|
| 10 million years | 8,535 | 500 | 34 | 35 |
| 100 million years | 85,337 | 314 | 546 | 23 |
| 1 billion years | 853,339 | 3,126 | 3,549 | 213 |
| 10 billion years | 8,533,337 | 1,954 | 34,952 | 133 |

Check the partition locally with the first command. The second needs an engine built with C or Rust proposals and batched arithmetic. It uses a local shell function in place of Slurm. The test builds a 2.5-year proof in each direction, mixes five direct and five C-assisted decisions, joins them in nine jobs, and compares the serial and distributed audit results. It exercises missing, duplicate, stale and altered records. The test does not submit jobs.

```sh
python3 -I allocation/test_parallel_audit.py
python3 -I allocation/test_parallel_audit.py --engine "$work/engine"
```
