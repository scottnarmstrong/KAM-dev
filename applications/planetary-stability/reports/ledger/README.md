# What Lean checks in the 25-year summaries

The records here address one question that matters for the cluster estimate.
If Lean can check a record of 200,000 years in minutes, why budget
10,000 CPU-hours for one million years?

**The summary test verifies the record itself.** It checks integer
inequalities on each group of 25 years. **The trajectory test has to
derive bounds on real motion from polynomial data for every step.**
The long summary tests still have hypotheses about those steps.
The [cost estimate](../../ZOHAR.md#1-the-proof-worker-accounts-for-about-94-of-the-total)
uses a completed trajectory task, including its generator and all the
step checks.

| Years from the epoch | Blocks | Steps reported | Step proof still required | Statement and import |
|---:|---:|---:|---|---|
| 170,000 | 6,800 | 21,922,591 | Yes | [Source](Joint170.txt) and [printed hypotheses](Joint170Import.txt) |
| 200,000 | 8,000 | 25,763,427 | Yes | [Source](Joint200.txt) and [printed hypotheses](Joint200Import.txt) |
| 250,000 | 10,000 | 32,163,699 | Yes | [Source](Joint250.txt) and [printed hypotheses](Joint250Import.txt) |

The shorter records are prefixes of the longest one. Run lengths in
this table do not add. Each row has two types of Lean result.

1. Closed results include `complete`, `counts`, `lengths`, `matrices`
   and `ready`. They establish the stated properties of the encoded
   integers. For example, `complete` joins two records at a common tick,
   cumulative step count and number of half steps. The number of stored
   blocks determines the elapsed time. The kernel checks the numerical
   tests with `decide +kernel`. There are no compiler decisions in the
   assumption lists of these results.
2. `motion` and `epoch` are implications. Look for `left`, `right` and
   `common` in the import report. They require two streams of polynomial
   witnesses and the link across the change of frame at year 150,000.
   The [formal hypotheses](../../formal/million/pilots/BookTransfer.lean)
   ask for subdivision counts, matrix rows, endpoint joins, field residuals
   and squared-distance bounds. They also require the specified frames and
   the same physical state at their meeting point. With those hypotheses
   [the conclusion](../../formal/million/pilots/BookMotion.lean) gives
   existence, uniqueness, barycentric identities, separation and the
   listed distance ranges at every time. The broader `motion` theorem
   allows perturbations of size $10^{-32}$ in the maximum component norm, using
   AU and AU per Julian year. The [initial state](../../formal/SS9/Result.lean)
   converts back from the internal velocity units.

A theorem can have only the three standard assumptions in `#print axioms`
and still require explicit arguments. Always read `#check` as well.
None of the log files contains a proof that a stream satisfies the local
conditions. The external solver separately makes its own
[interval argument](../../continuation/README.md).
The [SS9L trajectory proof](../../README.md#the-ten-body-claim) uses
its own bounds, including the semimajor axes. Its step counts and the
external solver's counts are allowed to differ.

## From log records to an integer theorem

Each [compressed file](logs/) contains the original text of one
segment's `run.log`. They contain only a header, integer records and
a final marker. The [integration record](../integration-250000.json)
gives the digest of each *decompressed* segment. The 170,000-year case
uses the first 800 blocks of the third segment. Its digest includes
the initial header giving the original target of 200,000 and no final
marker.

* [book_data.py](../../formal/million/pilots/book_data.py) parses each
  four-line record. It packs the extrema in base $2^{64}$ and the
  exponents in base $2^{10}$. Signed values use fixed offsets. It
  reverses the translation and checks the exact input bytes. The time
  scale is 128 ticks per year. Each row covers 3,200 ticks and has
  `2 × steps = 6,400 + half_steps`.
* [book_sources.py](../../formal/million/pilots/book_sources.py)
  writes Lean definitions in modules of 400 blocks. [BookIndex](../../formal/million/pilots/BookIndex.lean)
  checks the order, offsets, counts and inclusion of the recorded integer
  bounds. [BookSingle](../../formal/million/pilots/BookSingle.lean)
  proves consequences of the check. [BookRanges](../../formal/million/pilots/BookRanges.lean)
  combines the modules and verifies the bounds in millionths of an AU.
* [BookRows](../../formal/million/pilots/BookRows.lean) and
  [BookFrame](../../formal/million/pilots/BookFrame.lean) link the
  recorded norms to the required per-step tests.
  [BookStream](../../formal/million/pilots/BookStream.lean) defines
  a stream and its time grid. [BookLengths](../../formal/million/pilots/BookLengths.lean)
  gives the passage to real distances when the local checks hold.

These modules split the older calculation into small compilations
using default Lean limits. The checker compares the 170,000- and
200,000-year statements with their historical printouts. The distance
definitions are now in the `Joint` namespace of each statement.


## Reproduce the checks

Starting in `applications/planetary-stability`, these commands need
only Python 3.10+ and its standard library, including `lzma`.

```sh
python3 -B -m checks.ledger
python3 -B -m checks.ledger --sources
```

The first command compares the decompressed bytes, closed results,
assumptions, hypotheses and recorded files. The second additionally
regenerates all the Lean source in memory and checks its digests.
Neither invokes Lean.

To repeat the kernel checks, first set up the [pinned Lean
environment](../../formal/README.md). Python 3.11+ and the local
Mathlib checkout and cache are required. No orbit solver, annual
binary data or cluster kit is needed. Use a fresh output directory.
The first command below builds only the necessary modules and imports.

```sh
cd formal
python3 -B build.py pilots BookTransfer
out=$(mktemp -d)
python3 -B million/pilots/book.py "$out/proofs" --through 250000
python3 -B million/pilots/book.py "$out/proofs" --through 250000 --audit
for label in 170 200 250
do
  cmp "$out/proofs/Joint${label}Import.txt" "../reports/ledger/Joint${label}Import.txt"
done
```

[book.py](../../formal/million/pilots/book.py) assembles the three
statements. To stop earlier, change both dates to `170000` or `200000`
and omit the later labels. The `--audit` mode checks source and object
digests and imports the conclusions again. A new compilation needs
a fresh directory.

The [summary](summary.json) lists the exact Lean version, dependency
digests, input records, bounds, and per-module process times. The
[compilation](compute.time) and [audit](recheck.time) used 113.40 and 8.09
CPU-seconds. These are enclosing timers for the two invocations of
`book.py`. Only the local output directory in the command lines was
replaced by `$out/proofs`. See the [original file hashes](original.sha256).
The [transcript](log) includes individual timings. The
preliminary build of `BookTransfer` and its imports is separate.
None of these timers enters the 10,000 CPU-hour estimate.
