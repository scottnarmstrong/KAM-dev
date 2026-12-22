# Preparing quadratic charts on a cluster

The [quadratic proof](README.md) needs the **same chart** on both sides of each join. This driver starts from two proposed tables for the orbit and its first variation. It computes a common sequence of chart values in each time direction, then runs the full Lean checks in parallel. There is no assumption that the fits will work over the target duration.

## Why workers can start independently

For a fixed state and first variation, the second variation obeys an inhomogeneous linear equation. Over a piece, the map from its initial chart $Z$ to any sampled chart has the form

$$
Z \longmapsto A Z + Q.
$$

$A$ has 12 rows and 12 columns, and $Q$ has 12 rows and 78 columns. Each worker propagates the identity for $A$ and the zero initial tensor with forcing for $Q$. This removes the need to know $Z$ while processing that piece. The worker uses [the C++ generator](bend.cpp) at scale $2^{160}$, 64 additional fractional bits compared with the checked chart. These are approximate transfer maps. Rounding and the truncated series can affect their accuracy.

Compose the local maps in time order. If the total map from the epoch to a sample is $P Z_0 + R$, choose $Z_0$ to minimize the sum of squared entries over the selected samples. [affine.py](affine.py) accumulates $P^\top P$ and $P^\top R$ with integer arithmetic. It solves the resulting 12 equations with 78 right hand sides by fraction-free elimination and exact rational back substitution. The epoch sample contributes an identity matrix. Round the answer to the $2^{-96}$ chart grid, propagate once through the saved maps, and round each proposed boundary value. This whole procedure is outside the proof.

The fit minimizes an average. A single excessive row sum can make the check fail. The [merge](transfer.py) tests the proposed chart at the piece boundaries. Only the Lean replay checks **all vertices, continuous residuals and actual endpoint discrepancies**. No transfer or least-squares equality becomes a hypothesis of the final theorem.

## Small local test

From `applications/sjsu/native`, follow the [build instructions](README.md#replay-the-example). Use a new quadratic runtime after updating the C++ generator. The Slurm test uses a shell function that runs ranks sequentially on the local machine. It cannot submit jobs.

```sh
python3 -I tensor/test_parallel.py
python3 -I tensor/test_parallel.py --runtime "$work/quadratic"
```

The second command tests three pieces per direction, two quarters per piece. It checks interruption and restart, a missing response, changed data, inconsistent fits, five joins and six compiled decisions. It regenerates the proposed polynomial streams. For an inspectable plan and script use

```sh
run="$work/short"
python3 -I tensor/parallel.py demo --runtime "$work/quadratic" --out "$run"
python3 -I tensor/parallel.py show --out "$run"
python3 -I tensor/parallel.py script --out "$run" --workers 2 > "$work/demo.sh"
bash -n "$work/demo.sh"
```

The demo plan has stage sizes `6 2 6 2 2 1`. Run it locally without a scheduler using the following loop **only for this demo**.

```sh
set -e
stage=0
for count in 6 2 6 2 2 1
do
    for ((i=0; i<count; i++)); do
        python3 -I tensor/parallel.py job --out "$run" --stage "$stage" --id "$i"
    done
    stage=$((stage+1))
done
python3 -I tensor/parallel.py audit --out "$run" --regenerate
```

## Keep an existing initial chart

An epoch `.pin` contains the starting state, the signed moving frame and the 936 independent coefficients of the quadratic correction. If a pilot has already fitted this correction, pass `--forward-pin` or `--backward-pin` or both to `prepare`. The driver fits each omitted direction as before.

Preparation checks the length and encoding, compares the complete epoch row with the matching table and checks the initial frame and chart row sums. It copies each supplied pin to the plan and records its SHA-256 digest. The `initial` field in `show` and `audit` identifies the fixed directions. A supplied direction uses zero fitting samples. The merge still propagates its chart using the response maps. Lean checks the full proposal and all joins, including the prescribed first and last chart in each piece.

If the starting frame changes from $A$ to $D$, the coordinates change by $M=A^{-1}D$. Each symmetric matrix $Z_i$ of the quadratic correction changes to $M^\top Z_i M$. [The change of basis tool](reframe.py) works in rational arithmetic on the input integers. It rounds the scaled frame to the checkpoint grid before forming $M$, then rounds each transformed coefficient once to that grid. Both the old and new frames must be invertible. This preserves the local parametrization up to rounding. A change of basis alone gives no bound on curvature over a longer interval.

See [the two-sided trial](../checkpoints/basis/billion/README.md) for the signed input conventions, example files and a complete run. The new options change the driver digest. Start a fresh plan when updating the code. Keep the original revision for any existing plan.

## Preparing a larger run

Supply two first-order [tables](../README.md#checkpoint-format) of equal length. Both must start at the epoch, using reversed velocities and velocity rows for the backward calculation. All eight quadratic settings use the stricter Giga polynomials and joins, even for ten million years. A table prepared with the looser linear ten-million-year tolerances can fail. The [original tight designs](../quadratic/README.md#four-designs) require a frame norm at most 2.5 and a proposed inverse norm at most $9.99T$. The [staged designs](STAGES.md#four-schedules) allow the same inverse norm and raise the frame and chart limits to 3 and 1. Use `--design 1000staged` for the staged billion-year bounds or `10000staged` for ten billion years. Choosing the duration sets limits. The conclusion always covers the actual input length.

```sh
run="$work/plan"
python3 -I tensor/parallel.py prepare --runtime "$work/quadratic" --out "$run" \
    --design 1000 --forward "$work/forward.bin" --backward "$work/backward.bin" \
    --span 10000 --unit 500 --stride 10000 --every 25
python3 -I tensor/parallel.py show --out "$run"
python3 -I tensor/parallel.py script --out "$run" --workers 4096 --per-node 32 > "$work/run.sh"
bash -n "$work/run.sh"
```

All lengths count quarter years. `--span` is the interval between supplied rows and must divide 10,000. `--unit` is the number of quarters per compiled decision. `--stride` controls how often a response is saved **within** a piece. Both must divide `--span`. The fit includes the epoch, every `--every`-th response and the end. The responses within a piece all act on the same initial value. By default the generator uses 28 edge coefficients and 13 acceleration coefficients. `--terms`, `--order` and `--retry` have the same meaning as in the [interval driver](README.md#check-a-supplied-interval).

Review the script before running it inside an existing allocation. Follow the [shared-filesystem and node-local scratch guidance](../allocation/README.md#before-reserving-cores). The script uses [srun](https://slurm.schedmd.com/srun.html) and never calls `sbatch`.

| Stage | Work |
|---|---|
| 0 | Each task computes independent transfer maps from prescribed first-order data. |
| 1 | One serial task per direction uses the supplied chart or fits one and proposes the boundary values. |
| 2 | Each job checks its piece with the required initial and terminal values. A piece can contain several compiled decisions. |
| Later stages | Join neighboring segments in a balanced tree, carry unpaired segments forward, then join the two directions and audit. |

For stages 0 and 2, job `2*k` is forward piece `k` and `2*k+1` is backward. Each stage must finish before the next starts. As in the [first-order launcher](../allocation/README.md#splitting-a-run-into-shorter-reservations), use `--first` and `--last` to reserve fewer cores for the fit and joins. Within one stage, select a range with `--start` inclusive and `--stop` exclusive. A failed stage stops the script. Repeating a stage rechecks saved jobs. The fit stage recomputes the fit and compares it with any saved result. Use a new plan if the inputs or build change.

## Limits of this method

* Both serial tasks operate on the saved maps. They do not repeat the particle integration. At one billion years each way with a span and stride of 10,000, the 800,000 maps alone take **20.736 GB** before metadata. Each additional sample per piece adds the same amount. The two tables of chart endpoints take about **17.05 GB** more, before indices.
* At `--unit 500`, those 800,000 pieces mean 16 million compiled decisions and almost as many joins. The [2,500-year example](block/README.md#cpu-cost) used 10.51 MB for 79 public proof objects. Scaling the same bytes per year to a billion years each way suggests 4.2 TB for those files alone. The filesystem load, root imports and final assumption reports could be substantial. Calibrate larger units on the intended machines and test the joins before scaling. Total proof storage and cluster throughput remain unmeasured.
* If the fit misses a bound, inspect the first-order basis and the samples used to choose the chart. If the fit succeeds but a proof fails, the discrepancy between proposed and recomputed chart values is one possible cause. Increasing the expansion orders may help. All checks still apply to the actual data.
* `audit` checks the proof tree, all prescribed endpoints and printed assumptions. `--regenerate` repeats proposal generation for the numerical proofs. The audit does not rerun the untrusted fit or establish that a cluster worker is trustworthy.
