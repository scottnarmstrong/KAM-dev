# A short test of the compiled Lean checker

From the application directory, use the same `work` and toolchain as in
[the timing pilot](../../formal/README.md#reproduce-the-three-timings).
Run this check after building the engine. It needs no long integrations.

```sh
python3 -B million/checkpoints.py "$work/inputs"
python3 -B formal/million/pilots/witness_examples.py \
  "$work/engine" "$work/inputs" "$work/examples"
```

The [driver](../../formal/million/pilots/witness_examples.py) runs the actual
[acceptance function](../../formal/SS9L/Route.lean) with the
[production predicate](../../formal/SS9L/SizePath.lean) on one tick
from the epoch and a split tick at $999{,}751 + 15/128$ years on the clock
of the independent late trial. One tick is $1/128$ Julian year. The C++
and Rust programs generate the input twice, with full and shortened
coefficients. The driver requires identical initial and final nodes
and identical numbers of steps.

| Input | Steps | Full proposal, bytes | Short proposal, bytes | Accepted | Rejected |
|---|---:|---:|---:|---:|---:|
| [First tick](EpochProbe.txt) | 1 | 1,611,689 | 843,709 | 2 | 9 |
| [Late tick](LateProbe.txt) | 2 | 2,556,694 | 1,452,524 | 2 | 9 |

Both versions pass in each case. The next five examples double the
requested duration, decrease the step count, require a return to the
left node, replace the proposed inverse at the right node with zero,
or add a trailing character. Each changes one condition and fails.
The last four examples negate just the first packed polynomial for
position, the variation of the solution, the radial factor or the force
derivative. Each change flips one sign bit while preserving lengths,
dates and endpoints. All eight of these changes across the two
ticks fail.

The [results](results.json) give the input digests, zero-based indices
of altered bytes, eleven outcomes per case and process times.
One `native_decide` per tick checks the list of eleven Booleans.
The [epoch](EpochProbe-import.txt) and [late](LateProbe-import.txt)
reports show independent imports of the two results. The local
[epoch](EpochProbe-assumptions.txt) and [late](LateProbe-assumptions.txt)
logs print the same private decision names in shortened form.
Use a fresh destination for each rerun.

This is a test of the installed checker on specified inputs.
Its two lists of results do not prove that the calculation will
succeed on other intervals. The [general proof](../../formal/SS9L/SizePath.lean)
explains what a successful test implies. These optional timings
are excluded from the [allocation](../../ZOHAR.md).
