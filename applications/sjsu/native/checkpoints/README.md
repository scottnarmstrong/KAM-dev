# Preparing SJSU checkpoint tables

The [proof driver](../README.md) needs a state and a variational frame at each end of every piece. Here we generate **proposals**. Even perfect agreement at all the joins leaves the intervening orbit to check in Lean. The million-year plan already has its [own tables](../../validated/SJSUFull/Schedule/Input.lean).

Run the examples from `applications/sjsu/native/` with the shared `work` directory and `engine` from the [build instructions](../README.md#start-with-a-short-test). Use a C11 compiler, GMP headers and library, and a C++20 compiler supporting signed and unsigned 128-bit integers. The coarse fit also needs NumPy. Both proposal executables run as separate processes. The engine can use either direct Lean proposals or the optional C hints for the proofs.

```sh
python3 -I checkpoints/tools.py --out "$work/propose"
python3 -I checkpoints/test.py --engine "$work/engine" --tools "$work/propose"
```

The [optional Rust variation step](../rust/README.md) is available in the endpoint generator. Add `--with-rust` to `checkpoints/tools.py` when building a new directory. Changing the generator invalidates in-progress corrections that use the old tool identity.

Set `GMP_CFLAGS` and `GMP_LIBS` if needed. The test uses three one-year pieces per direction at each of the 10, 100, 1,000 and 10,000 million-year settings. It also runs the fast pilot for 5,000 years each way from existing checkpoints. It simulates arrays locally, including out-of-order batches, omissions, restarts, altered rows, the wrong velocity sign and a failed terminal comparison. It has no scheduler access requirement.

## Choose a starting point

- **Saved prefix.** Continue a [binary table](../README.md#checkpoint-format) serially using [resume.py](resume.py). For parallel workers, [continue the same table with corrections](#parallel-continuation-of-a-saved-prefix). An existing complete table can go straight to the [row check](#inspect-the-data).
- **Saved pilot snapshots.** [Restore denser samples in parallel](#parallel-restart-from-sparse-pilot-data) to fit a basis before the corrections. A pilot snapshot stores less precision in the orbital state than a proof checkpoint.
- **Independently chosen basis.** [Compare a supplied matrix](basis/README.md) with a saved pilot, check the norm calculation on the stored samples using integers, or start corrections with that matrix.
- **New long calculation.** Run a [coarse pilot and fit](#pilot-and-parallel-corrections) in each direction and then correct pieces concurrently. The number of passes needed at large durations is unknown.

### Serial continuation

On the cluster, to complete a reverse table with 3,211 records through 8,025,000 years, set `prefix` to its path. This example proposes **790 additional pieces** of 2,500 years. The output is `$work/minus/backward.bin`. A saved forward prefix uses `--side F` and produces `forward.bin`.

```sh
python3 -I checkpoints/resume.py --engine "$work/engine" --tools "$work/propose" \
    --out "$work/minus" --side B --million-years 10 --pieces 4000 \
    --prefix "$prefix" --chunk 10
```

The prefix must start at the epoch, include exactly one copy of each endpoint and have the [worker's velocity signs](../README.md#checkpoint-format). [translate.py](translate.py) converts complete 160/96-bit `SJSU1` text logs, including the backward change of signs. Without `--prefix`, continuation starts from the published [ten-million-year epoch](../../validated/SJSUFull/Ten/Examples.lean). That frame may be unsuitable for longer durations. Reusing the same arguments resumes completed chunks. The C/GMP generator's endpoint rounding can differ from other generators. Check each resulting piece in Lean.

### Parallel continuation of a saved prefix

Use [suffix.py](suffix.py) to keep an existing fitted basis and propose just the missing 2,500-year blocks. This requires at least one complete block in the supplied file. Set `prefix` to the absolute path of the saved prefix. The following example would finish a backward table for ten million years on a cluster. It performs a serial pilot over **only the missing duration** and writes a script for the parallel corrections.

```sh
d="$work/negative-tail"
python3 -I checkpoints/suffix.py plan --engine "$work/engine" --tools "$work/propose" \
    --out "$d" --side B --million-years 10 --pieces 4000 --prefix "$prefix"
python3 -I checkpoints/arrays.py --tools "$work/propose" --out "$d" \
    --passes 3 --group 1 --capacity 1000 --throttle 256 > "$work/negative-tail.sh"
```

Review the proposed batch sizes and the resource requirements with your site. Run `bash "$work/negative-tail.sh"` on the cluster with the site options for `sbatch`. Wait for the final job to succeed. Use the same `--group` and, if selected, `--full-degree` flags for the join.

```sh
python3 -I checkpoints/suffix.py join --tools "$work/propose" \
    --out "$d" --prefix "$prefix" --group 1
python3 -I checkpoints/diagnose.py --engine "$work/engine" --side B \
    --million-years 10 --pieces 4000 --table "$d/backward.bin"
```

`--pieces` includes the existing prefix. For instance, if it contains 3,211 records, then 3,210 blocks already have proposed inputs. The plan above prepares 790 new blocks. The pilot converts the last supplied checkpoint to its own lower precision. The corrections start at the **exact supplied integer row**. The join checks the prefix digest and the common row, includes that row once, and places the full table in `backward.bin` or `forward.bin`. The file `proposed/table.bin` inside the work directory holds just the suffix, starting at the shared row. Only the complete table is suitable for the proof driver. Different continuations may give different records at the same date. Keep the regenerated suffix together. Splicing it into another table requires the corresponding Lean segment checks at the prescribed boundary.

The [cost example](../bench/README.md#cost-of-preparing-checkpoints) compares the two continuation methods. If the corrections fail, inspect the reported gaps, allow more passes or try serial continuation in a fresh directory. If the fixed basis is unsuitable, fit a new one and regenerate the whole table.

The optional test below performs real proposal work on two new blocks per side, starting from the first [benchmark checkpoint pair](../bench/README.md#repeat-a-small-calibration). It checks the preserved bytes, the completed suffix and rejection of changed files with a simulated scheduler. Allow several minutes. It submits no jobs.

```sh
python3 -I checkpoints/test.py --engine "$work/engine" --tools "$work/propose" --finish-suffix
```

## Parallel restart from sparse pilot data

A pilot can save every tenth row and keep the rounding carries for its frame. Workers can then fill in the nine intermediate rows independently. This helps if a long serial pilot is already available. It cannot remove the first serial pass from a new calculation.

The input begins with `SJSU-PILOT 1 F 100000000 25000` for a 100-million-year forward pilot sampled every 25,000 years. Use `B` for backward. Each subsequent line is a complete `SNAP` record from [the pilot](pilot.cpp), including the frame and its rounding carries, from year zero through the stated duration. Time labels count positive elapsed years in either direction. Keep the original signs. Provide the initial basis selected by [the demo](../demo.py). The stride must divide the duration and be a multiple of the requested output spacing, normally 2,500 years.

To select rows from an existing serial `coarse.py` run, set `serial` to its output directory and choose a new path for `snapshots`. Skip this step if you have the text file. Export checks the recorded chunks and never launches a new integration.

```sh
snapshots="$work/forward.snap"
python3 -I checkpoints/resample.py export --engine "$work/engine" --tools "$work/propose" \
    --serial "$serial" --stride 25000 --out "$snapshots"
```

On the cluster, prepare a cache and a script for an existing Slurm allocation. For the header above there are 4,000 independent jobs. Each job advances the **entire gap** in one process and reads the resulting sample file into memory. Size the stride and output spacing before using another header. The example uses 25,000 years and 11 rows per job. A rank processes every 256th job in the example. Both ends of every job must reproduce the input bytes. A different floating-point environment may prevent the restart. Preparation and printing the script do no integration.

```sh
p=checkpoints/resample.py
cache="$work/snap-F"
d="$work/fit-F"
python3 -I "$p" prepare --engine "$work/engine" --tools "$work/propose" \
    --cache "$cache" --input "$snapshots" --side F --million-years 100
python3 -I "$p" script --cache "$cache" --workers 256 > "$work/restart-F.sh"
```

The next commands perform the work. Run the first inside the allocation. Repeating it validates and skips saved chunks. To retry one task, use `python3 -I "$p" job --cache "$cache" --id 0` with the task's zero-based index. Fit checks every record and refuses an incomplete set. It produces the same files for [correction passes](#pilot-and-parallel-corrections) as `coarse.py`. Use the same `d` for `arrays.py` and choose a separate directory for the other direction.

```sh
bash "$work/restart-F.sh"
python3 -I "$p" fit --cache "$cache" --out "$d"
```

**What was tested.** In six-year examples on both sides, the serial and restarted paths yield identical sample rows, fitted starting matrices and proposed states. The test below also rejects corrupt data, missing jobs and incompatible inputs. Separately, the first and last 25,000-year intervals of a saved 100-million-year forward pilot reproduced both boundary snapshots. All intermediate jobs are still needed. This comparison checks restart behavior only. Every orbit and frame proposal still needs correction and Lean verification.

```sh
python3 -I checkpoints/test_resample.py --tools "$work/propose" --engine "$work/engine"
```

## Pilot and parallel corrections

This example prepares **5,000 years each way** with the 100-million-year tolerances. The number of pieces per direction for a full run is 4,000 at 10 million years, 40,000 at 100 million, 400,000 at one billion and 4,000,000 at ten billion. Use a fresh directory for each design and duration. Save identical paths on every node.

```sh
m=100
n=2
for side in F B; do
    d="$work/fit-$side"
    python3 -I checkpoints/coarse.py --engine "$work/engine" --tools "$work/propose" \
        --out "$d" --side "$side" --million-years "$m" --pieces "$n"
    python3 -I checkpoints/arrays.py --tools "$work/propose" --out "$d" \
        --passes 3 --group 1 --capacity 1000 --throttle 256 > "$work/fit-$side.sh"
done
```

These commands run the pilot and print two submission scripts. The pilot takes time proportional to the requested duration, even when the proof workers will run in parallel. Inspect the scripts and the sampled fit (`rough/fit.json`) before reserving time. On a cluster, run each script with `bash` and any required site arguments for `sbatch`. See the [Slurm instructions and recovery procedure](../README.md#prepare-a-longer-run). The two directions are independent and have separate throttles. One task handles `--group` consecutive pieces. Larger values reduce the number of tasks and small files. The default is eight. A job checks just its assigned rows. The merge verifies the digest of the complete table. If the file changed during a pass, runs that touched damaged rows can require a fresh directory.

For the small example you can instead run these commands directly, without Slurm. Each pass evaluates up to four 2,500-year pieces in total across the two directions.

```sh
for side in F B; do
    d="$work/fit-$side"
    for pass in 0 1 2 3; do
        for id in 0 1; do
            python3 -I checkpoints/shooting.py job --pass "$pass" --group 1 \
                --out "$d" --tools "$work/propose" --id "$id" || exit 1
        done
        python3 -I checkpoints/shooting.py merge --pass "$pass" --group 1 \
            --out "$d" --tools "$work/propose" || exit 1
    done
    python3 -I checkpoints/shooting.py final --pass 3 --group 1 \
        --out "$d" --tools "$work/propose" || exit 1
done
```

### What the correction does

1. [The pilot](pilot.cpp) proposes the orbit and samples a variational matrix. [The fit](balance.py) uses a singular value decomposition, column scalings and shears to reduce its largest absolute row sum while controlling a sampled inverse norm. The initial matrix is rounded to a dyadic grid. These are sample diagnostics. A peak between samples can invalidate the fit.
2. Pass zero independently integrates each piece from its proposed state with frame $2^{-14}I$. Scaling the terminal frame by $2^{14}$ gives a proposed derivative $A_i$ across that piece. Subsequent passes start with the actual proposed frames.
3. [The merge](shooting.py) compares actual endpoints with the next starts. When correction is needed, it fixes the epoch and sweeps forward, predicting a new endpoint from the computed endpoint plus $A_i$ times the correction to the start. It uses this update on the state and on every frame column. It neglects the dependence of the derivative on the state and rounds to integers. The next parallel pass measures the remaining errors.
4. A candidate is ready for Lean checks only after a pass with the fitted initial frame and zero failed proposal joins. At multiples of 10,000 ticks the allowed differences in stored integers are $2^{50}$ and $2^{40}$ for the state and frame at 10 million years, $2^{30}$ and $2^{34}$ at 100 million and one billion, and $2^{19}$ and $2^{29}$ at ten billion. Inside a block both differences must vanish. See [Ten.vertex](../../validated/SJSUFull/Ten/Vertex.lean), [Giga.nearby](../../validated/SJSUFull/Giga/Plans.lean) and [TenGyr](../../validated/SJSUFull/TenGyr/Rules.lean).

A pass writes `pass-N/result/comparison.json` or, on success, `proposed/comparison.json` and `proposed/table.bin`. The report identifies the first failing C/GMP proposal join and the largest discrepancy of each kind. An index of 1 denotes the end of the first piece. Later passes can reuse a finished proposal. If corrections are converging slowly, rerun the submission generator with a larger `--passes` and keep the other options unchanged. If errors grow, revisit the pilot, sampling or basis. Changing the group size, degrees, tools, inputs or code requires a fresh run. The optional `--full-degree` forces higher-degree C proposals and can change the endpoints.

Raw checkpoint storage is 2,592 bytes per row, about 104 MB per direction for 100 million years, 1.04 GB at one billion and 10.37 GB at ten billion. Budget several copies for the pilot, start and end tables from each pass, plus restart records and proof storage. Keep one stable build and disjoint output directories.

## Inspect the data

Run the following checks after both tables are ready. [Inspect.lean](Inspect.lean) applies the plan's epoch and vertex tests to the recorded rows, including the inverse residual and orbital windows. The report includes the largest row sums of the frame and proposed inverse. The proof workers still need to check every intervening quarter year.

```sh
for side in F B; do
    python3 -I checkpoints/diagnose.py --engine "$work/engine" --side "$side" \
        --million-years "$m" --pieces "$n" --table "$work/fit-$side/proposed/table.bin" || exit 1
done
python3 -I sjsu.py prepare --engine "$work/engine" --out "$work/proof" \
    --million-years "$m" --pieces "$n" --forward "$work/fit-F/proposed/table.bin" \
    --backward "$work/fit-B/proposed/table.bin"
python3 -I slurm.py --out "$work/proof" > "$work/proof.sh"
```

If a proof fails, add `--piece k` to the row check to replay just the zero-based piece `k` with the direct Lean proposals. This can take several minutes. It reports either the first failing tick and the affected tests or a terminal mismatch. An external polynomial hint can fail even if the direct proposal succeeds. Keep `--unit` consistent with the proof plan if using shorter pieces. [The proof driver](../README.md#prepare-a-longer-run) checks the selected proposals, joins the proofs, and audits the exact numerical assumptions.
