# Rebuild the ten-body experiment

Start at the [allocation calculation](../ZOHAR.md) for a check that takes seconds.
This page explains how to rerun the measured arithmetic. It also describes how to
set up a longer proof attempt. **No million-year Lean certificate is distributed.**

## What to build

The [input](../inputs/model.json) has nine Sun-relative three-vectors for positions
and nine for velocities, hence 54 components. Time zero is JD 2440400.5. The
[physical claim](../README.md#the-ten-body-claim) uses AU and Julian years.

| Source | What to look for |
|---|---|
| [SS9](SS9/) | The exact initial data, Newtonian equations, error comparison, existence, uniqueness and gluing. [Join150](SS9/Join150.lean) checks integer matrix products at the change of frame. |
| [SS9L](SS9L/) | The specialization used by the million-year checker. [SizePath](SS9L/SizePath.lean) connects the executable test to dated path segments. [SizeResult](SS9L/SizeResult.lean) turns those segments into continuous statements. |
| [Annual](../million/kit/Annual.lean) | The conditional theorem when one has an admissible schedule of annual witnesses, including both frames at the common date. |
| [C++](native/emit.cpp) and [Rust](native/propose.rs) | Propose polynomials, approximate inverses and endpoints. [producer.py](million/producer.py) builds fixed-degree and adaptive variants. The solver is outside the arithmetic checker. |
| [Worker](native/cluster.py), [path generator](million/paths.py), [grid](million/grid.py) and [kit](../million/kit/README.md) | Generate temporary Lean files, run the compiled tests, check endpoints, store proofs and reimport the result. |
| [Kepler-47](k47/README.md) | Separate five-body checker, constants, data, proof and timings. |

The million-year specialization uses source modules directly. Earlier builds produced
some of them from templates. Here the large frame literals use separate groups of
rows, and the proof identifying the epoch state uses smaller lemmas. Every source
module is checked at the default Lean proof budgets. The local build writes mirrors
of the specialized sources under `build/` so the frozen worker can import the same
objects by relative path. The historical [engine inventory](../cost/measurements/engine.json)
is a record of the timed run. Source layout changes and new wrapper scripts change
the digest of the complete engine. Compare the individual programs and theorem
reports when checking a rebuild.

## Dependencies and cost

Use x86-64 Linux, Python 3.11 or newer, Bash, GNU time at `/usr/bin/time`, coreutils,
Git, g++ with C++20 and AVX-512 IFMA intrinsics, rustc with edition 2021 support, and
elan with [Lean 4.35.0](lean-toolchain). The ten-body program has a scalar fallback
for x86-64 machines without IFMA. It can be slower. Use an existing Git checkout of
Mathlib at the revision in [lakefile.toml](lakefile.toml) with its built packages.
Set `SS9_PACKAGES` to the absolute path of the directory containing `mathlib` and
its siblings. The same variable is used by the worker. On a machine with no
cache, an optional setup in **this** `formal` directory is `lake update` followed by
`lake exe cache get`. This can require a large download. Point `SS9_PACKAGES` to
the resulting `.lake/packages`. The application never needs a core KAM build.

The [build script](build.py) invokes Lean on one module at a time with one thread.
The first solar build can take several minutes. Its records include hashes of
sources, dependencies and outputs. A repeated build reuses unchanged objects.
Use `python3 -B formal/build.py solar --plan` to see the module order or supply one
or more module names to build a subset and its imports. A full `solar` build also
links the native evaluator from Lean-generated C. The evaluator is required to
run the checks. The analytic implication alone does not require the C++ or Rust
programs.

The three groups cover 271 Lean modules in total. Run them sequentially.
The [standalone calculation](../cost/Allocation.lean) is separate. Its
[six theorems](../ZOHAR.md#check-the-arithmetic-in-lean) check the budget
arithmetic using only Lean's `Init` library.
The group `solar` checks 126 modules and builds the library used in the pilot.
The group `pilots` includes those 126 plus 38 additional modules for
[the calendar](../million/kit/Annual.lean), [frame estimates](million/pilots/Inverse.lean),
[refinement of an inverse](million/pilots/Newton.lean), [local motion](million/pilots/TrialPoints.lean),
[radial crossings](million/pilots/YearResult.lean), [integer summaries](../reports/ledger/README.md)
and [counterexamples to an extrapolation](million/pilots/FrameExample.lean). The
[test guide](million/pilots/README.md) includes the scripts to reproduce
the short physical proofs, frame tests and numerical table checks.
The 107 modules of
`kepler` concern the [binary system](k47/README.md). For example, after the
solar build the two remaining commands are

```sh
python3 -B formal/build.py pilots
python3 -B formal/build.py kepler
```

These commands check the mathematical implications in source files. A separate
run of the workers supplies the data and compiled decisions for a concrete time
interval. The historical [assumptions](../cost/measurements/assumptions.txt) and
[rebuilt proof](../cost/rebuild/audit.txt) can be inspected before running them.

## Reproduce the three timings

Run the following commands **from `applications/planetary-stability`** in a clean
checkout. Choose a writable, private directory outside the repository. Use a
scratch directory with at least 2 GiB free and start with 4 GiB RAM per worker.
Allow about 1,000 to 1,500 CPU-seconds for the measurement on hardware comparable
to the pilots. Command lines below run one task at a time.

```sh
set -eu
umask 077
export SS9_PACKAGES=/absolute/path/to/.lake/packages
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
work=$(mktemp -d)
echo "$work"
python3 -B formal/build.py solar
python3 -B formal/million/producer.py
python3 -B formal/million/pin.py "$work/engine"
python3 -B million/kit/bundle.py "$work/engine" 150000 "$work/pilot.tar.gz" \
  --pilot --trial 963250 999750
(cd "$work" && sha256sum -c pilot.tar.gz.sha256 && tar -xzf pilot.tar.gz)
(cd "$work/ss9-million" && ./run check && ./run smoke && ./run implication)
python3 -B cost/calibrate.py measure "$work/records" --kit "$work/ss9-million"
python3 -B cost/calibrate.py read "$work/records" --workers 128 --margin 25
```

For an optional [test of the compiled checker](../reports/probes/README.md),
run the two commands there between the engine build and calibration.
They exercise four valid and 18 deliberately altered witnesses and verify
the two lists of outcomes in Lean. Keep them outside the pilot timers.

`work` above is a shell variable. Keep its absolute path for subsequent commands.
For a cluster, transfer the archive with its checksum by a trusted route and
unpack a fresh copy for each timing. Run the measurement from the same source
revision on a compute node. The pilot has the epoch state and the two 150,000-year
frames. Its latest input date does **not** say that it contains the intervening
years. This sparse kit disallows production tasks. Use `./run jobs` to see the
full calendar or `./run work 0 0 0 --dry-run` to inspect the first worker.

[calibrate.py](../cost/calibrate.py) executes the commands listed in the
[worker guide](../million/kit/README.md#measure-a-worker). It records separate
GNU time logs for the 250-year generator, the 25-year worker and the 16-year
join. It then completes the small tree and checks the proofs again through a
fresh import. None of the build, preparation of the kit, final import or repeat
checks is inside the worker timer. On success it saves the inputs to the cost
calculation, including the calendar, the final theorem, the printed assumptions
and checksums. `read` validates the records and substitutes the three new times
in the [four-term calculation](../ZOHAR.md#four-numbers-to-add). Its default
`--ready 200000` describes the checkpoint supply for **production**. This option
is independent of the pilot date. Change it in multiples of 50,000 years.
The [rebuilt pilot](../cost/rebuild/) provides a complete example of the expected
output. `python3 -B cost/calibrate.py read cost/rebuild` compares all 25 annual
witnesses, endpoints and theorem artifacts to the original pilot. See the
[timing comparison](../ZOHAR.md#repeat-of-the-original-25-years) for how the
records were collected.

For late stress tests, use the two optional trial inputs above. Each call also
replays as much as 249 years from the corresponding saved date. Allow several
minutes per test. The start of each proof is the *local* state reached by replay.

```sh
(cd "$work/ss9-million" && ./run local 963496 963497)
(cd "$work/ss9-million" && ./run local 999999 1000000)
```

## Preparing all the starting points

For an existing copy of `ss9-250000-inputs.tar` use the
[transfer and verification instructions](../reports/external/TRANSFER.md).
Otherwise the following steps can restore the selected seeds or regenerate
the entire inventory.

The [seed manifest](../million/seeds/manifest.json) identifies the selected
integer states as decimal text. `early` and `later` use the two frame choices.
`independent` comes from a separate numerical survey and can only be used for
local experiments. [checkpoints.py](../million/checkpoints.py) restores the
epoch from the [exact model](../src/model.py) and [initial frame](../inputs/frame.txt).
This inexpensive command also restores all the selected inputs and checks
hashes, matrix dimensions and the shared state at year 150,000.

```sh
python3 -B million/checkpoints.py "$work/inputs"
```

For an **optional** 250-year regeneration test use a frozen engine as above.
The first command tests the fixed-degree generator. The second uses the
adaptive generator and the new frame. Each can take a few minutes.

```sh
python3 -B million/checkpoints.py "$work/inputs" --engine "$work/engine" --through 250 --repeat
python3 -B million/checkpoints.py "$work/inputs" --engine "$work/engine" \
  --first 150000 --through 150250
```

For a shorter allocation see [the milestone plans](../reports/milestones/README.md),
including a cutoff at 170,000 in the middle of stage three (counting from zero).

To create a production kit one needs **all** the saved inputs at 250-year
intervals. If you have the [external solver's output](../continuation/README.md)
in `results/`, the following command copies and verifies the 802 files
through 200,000 years, including both frames at the common date.

```sh
python3 -B million/checkpoints.py "$work/inputs" --from-archive results --audit 200000
```

An archive organized for the checker should have
`inputs/early/t0.bin` through `inputs/early/t150000.bin` and
`inputs/later/t150000.bin` through `inputs/later/t200000.bin` in the work
directory. Each file is 47,968 bytes. The two files at 150,000 must have the
same state and different frames. Otherwise the command below can regenerate
missing checkpoints. At the measured generator rate, a cold regeneration to
200,000 years takes about **23 CPU-hours**. The script checks previously
restored files before skipping them. Add `--repeat` to regenerate even saved
outputs. It switches to adaptive proposals at 125,000. The comparison hashes
are in the [overlap record](../reports/overlap.json) and the
[second frame record](../reports/prefix-170000.json). For checkpoints
through year 250,000, use 250000 in place of 200000 in both the
generation and bundle commands. Those 1,002 files also use the
[additional checkpoint hashes](../reports/checkpoints-250000.json).

```sh
python3 -B million/checkpoints.py "$work/inputs" --engine "$work/engine" \
  --through 200000 --audit 200000
python3 -B million/kit/bundle.py "$work/engine" 200000 "$work/full.tar.gz" \
  --checkpoints "$work/inputs"
```

Unpack the production archive in a **different** directory.

```sh
mkdir "$work/production"
(cd "$work" && sha256sum -c full.tar.gz.sha256 && tar -xzf full.tar.gz -C production)
(cd "$work/production/ss9-million" && ./run check)
```

Follow the [production guide](../million/kit/README.md#production-kits-only). Start with a
short prefix. Check the first 50,000-year stage and its memory, I/O and timing
before reserving the balance. No command here submits anything to a scheduler.

## What success would mean

A tick is one 128th of a Julian year. The evaluator consumes a prescribed count
of steps with one or two steps per tick. The proof of `SS9L.Size.accepted`
relates the byte parser and integer tests to a `Part`. `Part.join` composes two
adjacent parts only when their shared node agrees. `SS9L.Bulk.correct` supplies
the correctness premise for the optimized tests. The change of frame at
150,000 years additionally requires an interface with the same physical state
and the verified matrices. `Part.later` yields the nearby statement and
`SS9L.Size.million` specializes to the exact epoch. The two paths, spanning
ticks 0 to 19,200,000 and 19,200,000 to 128,000,000, still have to be supplied.

Numerical proposals are data. Lean's `native_decide` trusts compiled Lean code,
the compiler, generated C, runtime and integer arithmetic. The printed
assumptions of each final result must contain precisely the expected compiled
decisions and the standard logical axioms. The fresh import checks both
statements without loading the evaluator. It does not recompute the decisions.
A trusted source tree and toolchain matter. File digests catch unintended
changes, and an independent arithmetic replay requires a fresh run.
