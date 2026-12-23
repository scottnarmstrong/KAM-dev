# SS9-1969 worker guide

This kit runs individual tasks offline. It includes no scheduler. Build it from
the source application with `formal/README.md`. The paths in the rest of this
guide are relative to the unpacked `ss9-million` folder.

* `./run check` prints `pilot`, `latest_input`, and separate counts of early
  and late inputs. The date describes the **shipped files**. Subsequent
  `prepare` commands write under `work/inputs`. See `data/identity.json` for
  the hashes, `data/summary.json` for the external calculation through
  250,000 years (200,000 for the smaller kits)
  and `data/independent` for any optional numerical trials.
* A **pilot** includes just the epoch and the two frames at 150,000.
  It can time the first 25 years, check the change of frame, advance once
  to 150,250 and run local tests. It cannot issue a production plan.
* A **production** kit has all the checkpoints through the stated date.
  It requires files through at least 150,000 years, including both frames
  at that date. After that it can schedule proofs for each covered stage. No interval follows from
  having a checkpoint. Only validated and joined paths certify motion.
  For the 250,000-year input set, see the
  [transfer instructions](../../reports/external/TRANSFER.md).

The target `LongCertified.epoch` concerns the fixed ten-body Newtonian model in `data/model.json`, starting at JD 2440400.5. It states existence, uniqueness, barycentric normalization, strict bounds for all 45 separations and three-percent bounds on all nine heliocentric osculating semimajor axes throughout the real time interval. The references in AU are 0.387, 0.723, 1, 1.524, 5.203, 9.553, 19.220, 30.115 and 39.485. The companion theorem `LongCertified.nearby` applies to a radius of $10^{-32}$ in the state norm. This is far smaller than observational uncertainty. See `engine/formal/build/million/SS9L/SizeResult.lean`, `SizeCheck.lean` and `SizeRead.lean` for the definitions.

C++ produces candidate polynomial paths. Rust supplies inverse matrices and can shorten the proposals. Lean checks the inequalities, dates and endpoints, with one `native_decide` per year. This uses the Lean compiler and runtime in addition to the usual foundations. The checker shared library is built from Lean's generated C. No hand-written numerical solver is linked into that evaluator. The final import checks the two theorem statements and exact lists of private compiled assumptions. Keep the toolchain and the proof files from a trusted source. Hashes detect accidental changes.

## Node test

Use x86-64 Linux, Python 3.11 or newer, elan with the pinned Lean 4.35.0 release and prebuilt Mathlib packages. `lakefile.toml` records the required revision. `SS9_PACKAGES` must point to a packages directory containing that Git checkout at `mathlib` and the built libraries of its dependencies. Use a shared writable kit directory, the same user on each node, and local scratch space for `TMPDIR`. Check the digest, unpack into a fresh directory, then run these tests inside `ss9-million`.

```sh
export SS9_PACKAGES=/absolute/path/to/.lake/packages
export TMPDIR=/absolute/path/to/local/scratch
./run check
./run implication
./run smoke
SS9_FORCE_SCALAR=1 ./run smoke
./run smoke --compact
./run pilot --compact
./run jobs
./run work 0 0 0 --dry-run
```

`check` verifies the original file manifests, the checker, the toolchain and the two frames at year 150,000. `smoke` joins two parts covering four ticks and checks that retries reuse existing records. `pilot` checks the entire first year in two parts, applies the physical theorem and imports it again, in disposable storage. The C++ generator uses AVX-512 IFMA when available and has an x86-64 scalar path. Measure on the intended hardware before requesting production time.

### Check the calendar before running it

`./run implication` checks the dates, task boundaries and compressed storage indices across the entire million years. It compiles `tools/Annual.lean` and uses the worker's join expressions to test all 20 possible finish dates. The imported proofs under `work/implication` have explicit hypotheses. A single schedule must supply common continuous endpoints, the correct initial state, and an accepted arithmetic witness for every year. The theorem permits independent choices between shortened and full polynomials each year. This test takes no position on whether every witness can be generated. It runs without a numerical evaluator.

### Measure a worker

For a repeatable allocation test, unpack a **fresh pilot**. From the original
source application use `python3 -B cost/calibrate.py measure RECORDS --kit KIT`.
This times the middle three marked commands below with GNU time. The same
sequence can be run by hand in the kit.

```sh
./run check
./run benchmark plan
/usr/bin/time -v ./run prepare 150250
/usr/bin/time -v ./run benchmark worker
/usr/bin/time -v ./run benchmark join
./run benchmark finish
./run benchmark audit
```

The small plan covers 3,200 ticks from the epoch. The worker must check all
25 years, including 30 split ticks. The timed join covers the first 16 years.
`finish` joins the rest and derives both physical conclusions. `audit` imports
them again and checks their assumptions. These tests use separate directories,
`work/benchmark` and `work/benchmark-result`. They do not install a production
starter. The worker and join refuse to time cached results. Keep records for
each processor type and load level. See `ZOHAR.md` in the source application
for how the measurements enter the estimate.

### Compressed proof files

For a large run, use `--compact` on **every** `work`, `audit-stage`, `finish` and `audit` command. It adds a storage layer to the same worker. Python needs the standard `lzma` module. Shared storage must support atomic hard links within one directory. The compact smoke test interrupts a task after two records, resumes it, checks two levels of joins including a carried record, and tests seven invalid files. The compact pilot also checks a whole year and imports the physical theorem.

In a production kit the optional `./run starter --replay` installs the available initial annual proofs and their complete 16-year joins when `data/starter` is present. Use it once before launching production. It sets up stage 0, regenerates the C++ and Rust proposals, compares them byte for byte by digest, checks their endpoints, and imports both physical statements for the full initial interval. See the `starter.years` field in `data/identity.json` for its length. To recompute every decision locally, omit this command. Standard and compressed worker outputs live in different directories.

## Production kits only

### A short run on the production grid

Prove the first 250 years in a new copy of the kit to calibrate the intended nodes. Omit the starter when measuring total cost. Use `./run plan 0` once. Run `./run work 0 0 I --compact` for each integer I from 0 to 9, with separate workers if available. Then execute `./run prefix 250` twice. This checks all 250 annual records and their endpoints, makes the required 16-year joins, produces `LongCertified.epoch` and `LongCertified.nearby`, and repeats the import. The second execution reuses the saved proofs. The annual decisions and complete 16-year joins count toward production. For a smaller test use a multiple of 25 years up to 250, with only the corresponding initial slots. The prefix command reads compact storage.

To test the next saved input and the complete 256-year join, use
`cost/boundary.py` in the source application after the 250-year proof.
See `cost/BLOCKS.md` there for an example. This extra test runs the
next worker and three joins in the same kit. It produces a continuous
275-year statement in `work/first275`. The optional prefix for transfer
to another kit remains limited to 250 years. See the [transfer test](../../cost/BLOCKS.md#moving-a-proof-to-a-kit-with-the-same-engine)
for the export and replay commands.

## Integer checkpoints and stages

Twenty stages numbered 0 through 19 have 50,000 years each. A stage is ready for `plan` when the integer trajectory reaches its right boundary. `prepare` takes an absolute end year divisible by 250. It starts at the last included integer checkpoint, publishes each new 250-year interval after checking its dates, and verifies all existing intervals on restart. The step at year 150,000 uses the same position and velocity in two verified frames. A step at any other checkpoint uses identical boundary data on each side.

```sh
./run plan 0
./run plan 1
./run plan 2
./run prepare 200000
./run plan 3
# Only if this kit also contains a starter
# ./run starter --replay
```

Use **one** `prepare` process for the entire kit. It can run concurrently with proof tasks for earlier completed stages. To prepare all remaining input, the command is `./run prepare 1000000`. This can take several days on one core. Then run `./run plan I` once per remaining stage I. Already prepared stages can be checked immediately. No stage depends on another stage's Lean work. Each proof requires the complete chain of preceding stages when assembled.

## Worker tasks

An individual command has the form `./run work STAGE LEVEL SLOT --compact`. For example, `./run work 0 0 0 --compact` checks years 0 through 25. Allow each level in a stage to finish before starting the next. Slots are inclusive and start at zero.

| Level | Slots per stage | Indices | Work per slot |
|---:|---:|---:|---|
| 0 | 2,000 | 0–1999 | 25 consecutive years |
| 1 | 3,125 | 0–3124 | Up to 16 adjacent annual proofs |
| 2 | 196 | 0–195 | Up to 16 results of level 1 |
| 3 | 13 | 0–12 | Up to 16 results of level 2 |
| 4 | 1 | 0 | Root of the stage |

The optional `--dry-run` prints the exact interval without computing it. Run disjoint slots concurrently. Repeat a failed or interrupted command to resume. Successful records are checked and skipped. If shortened coefficients fail an arithmetic test, retry that level-zero slot with `--full-coefficients`. This keeps the same endpoints. Investigate a repeated rejection before proceeding. No worker substitutes an unchecked interval. A task may replay up to 225 years of C++ evolution before generating its own proposals.

Use `./run audit-stage I --compact` after the root is available. To certify a prefix, run `./run finish YEAR --compact` where YEAR is a multiple of 50,000 and all preceding stages are complete. For a cutoff inside a stage, see [the stopping procedure](../../reports/milestones/README.md).
It keeps the production plans intact and can finish at any completed
25-year boundary. It was tested at 275 years. The 170,000-year example
there is a proposed run.

For the entire calculation use the following commands.

```sh
./run finish 1000000 --compact
./run audit 1000000 --compact
```

Keep the kit, its digest, all of `work` and the final logs. `finish` reads each proof, checks connected endpoints and assumptions, joins the paths on either side of the change, then produces `work/certified1000000/LongCertified`. `audit` checks the same material again including a fresh import. Each processes hundreds of gigabytes of uncompressed records at full scale. Use a separate allocation for the final tasks.

## Local trials in either kit

When `./run check` lists `t999750.bin` under `local_trials`, use `./run local 999999 1000000` to test one year near the far endpoint. The longer command `./run local 999750 1000000` checks 250 consecutive years starting at that independent numerical state. These calculations are serial and can take minutes and hours respectively. Add `--compact` to exercise the production storage and 25-year task sizes. Use the same options on restart. A failed shortened test can be retried with `--full-coefficients`. The theorem names are `LocalCertified.at_origin` and `LocalCertified.nearby`. A local trial cannot be used as evidence for the missing part of the epoch trajectory.

## Resource planning

Start the node trial with 4 GiB memory and 2 GiB local scratch per worker. The first uncompressed 25-year slot on the development host took 842 CPU-seconds and used about 600 MiB peak process memory. Check high water marks on the target system, especially for full coefficients. There are 40,000 such slots. Replay from each preceding checkpoint, compression, 66,700 higher-level tasks, and generation of missing checkpoints take extra time. A loaded, compressed slot including 25 years of replay took 1,119 CPU-seconds. Allow additional memory on the final jobs, for example 16 GiB, and measure a full 50,000-year audit before committing the remaining stages. The final join and import have yet to be tested at full scale.

The first 25 annual records occupied 12,936,443 bytes as separate files and 1,857,168 bytes as a group. One 16-year join used 127,040 bytes compressed. The extrapolation gives 82.8 GB of compressed proof records before extra files. Reserve 150 GB and at least 200,000 filesystem entries initially, then adjust using a full stage. Compressed tasks keep one small file per completed year until they have checked the archive and can publish the complete task. Interrupted tasks can leave temporary files. In the standard format, budget 0.7 TB and at least 8 million entries. Both formats use local temporary data, about 275 MB per year of the first task. The first 25 annual proposal files alone total 2,300,542,570 bytes. At that rate the run produces roughly 92 TB of temporary proposals over its lifetime. Each year's proposal can be discarded once checked. Use node-local scratch and measure actual traffic on the target filesystem.
