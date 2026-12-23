# A production task with the full replay cost

This test uses the same [production kit](../external/TRANSFER.md)
as the cluster plan, with inputs through year 250,000. It addresses
three questions about the proposed deployment.

1. Can a worker start at the last of the ten offsets? The last slot
   of [stage 4](before.json) starts 225 years after the saved date
   249,750. It regenerated those 225 years, made 25 annual proposals
   and checked 25 compiled decisions through year 250,000. This took
   **946.70 CPU-seconds** for all parts of that task.
2. Does the resulting endpoint agree with the archived one? The
   Rust encoding of the archived checkpoint matches the end of the
   25th annual proof, the end of the [16-year join](join.txt) and
   the start of a [further year](after.json) proved independently
   from the checkpoint. The final [26-year Lean theorem](statement.txt)
   uses 26 compiled decisions. Its clock starts at the state produced
   for year 249,975. It has no premise or conclusion connecting that
   starting state to the 1969 epoch.
3. Can the serial generator resume? Its [first further advance](next.json)
   generated 250 more years of candidate data. The [outer timer](advance.time)
   includes the command's input checks. Running it again verified and
   reused the saved result. A request to [plan stage 5](pending.txt)
   failed as expected because the full stage requires inputs through
   300,000. This experiment extends neither the external comparison
   past 250,000 nor the proof from the epoch past 275 years.

## Scope of the clocks

| Command | CPU-seconds including user and system | Record |
|---|---:|---|
| Last 25-year task of stage 4 | [946.70](worker.time) | [25 years](worker.txt) |
| Join last 16 annual proofs | [0.67](join.time) | [One join](join.txt) |
| Repeat the 25-year task | [0.38](reuse.time) | [Existing pack](reuse.txt) |
| Generate checkpoints through year 250,250 | [93.25](advance.time) | [New input](advance.txt) |
| Request the same endpoint | [0.67](resume.time) | [Existing input](resume.txt) |

For comparison, the [original rates](../../ZOHAR.md#four-numbers-to-add)
would price one such task at `841.77 + 225 × 0.41052 = 934.137`
CPU-seconds. The clean rebuild rates give `1,146.75 + 225 × 124.86 / 250
= 1,259.124`. The measured task includes compressed storage. Its replay
length is twice the mean of 112.5 years and the machine load varied.
Multiplying this observation by 40,000 would overcharge for replay.
None of these timings was used to set the 10,000 CPU-hour figure.

The [separate assembly](composition.json) joins the first nine annual
proofs, the production join and the additional year. The [checked proof](proof.json)
and [assumptions](assumptions.txt) refer to 3,328 accepted steps, of which
3,200 belong to the production task. That extra year and composition
are outside the worker timer. The [verification record](verified.json)
shows the per-year witness, module and endpoint digests. The shared
encoded endpoint is recorded under `bridge`. It also equals `right`
in the [first generator trial](../../cost/generator/trials.json).

## Repeat

From the application directory, `python3 -B -m checks.edge` needs
only Python. To repeat the actual worker and Lean checks, first follow
[the transfer instructions](../external/TRANSFER.md) through the
stage 4 dry run in a fresh production kit. Use the same `kit` and
`work` variables and set up scratch storage as in the
[worker guide](../../million/kit/README.md#node-test).
Allow about 20–25 CPU-minutes on a similar host.

```sh
(
  cd "$kit"
  export LC_ALL=C
  /usr/bin/time -v ./run work 4 0 1999 --compact
  /usr/bin/time -v ./run work 4 1 3124 --compact
  /usr/bin/time -v ./run work 4 0 1999 --compact
  /usr/bin/time -v ./run prepare 250250
  /usr/bin/time -v ./run prepare 250250
  cmp data/later/t250000.bin work/inputs/to250250/t250000.bin
)
python3 -B million/edge.py "$kit" "$work/cross"
python3 -B million/edge.py "$kit" "$work/cross" --audit
```

The [assembly program](../../million/edge.py) reads the actual
compressed proofs from the two stage 4 slots. It runs one new annual
check from the archived checkpoint. Its two invocations each import
the local theorem in a new Lean process. They leave the stage 4
production plan and completed tasks intact.
