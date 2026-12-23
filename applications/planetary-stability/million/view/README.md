# Read the numbers in the offline calculator

Save [million.html](million.html) and open it locally in a browser with JavaScript
enabled. All the data and code are in that one file. Section 2 opens with
**9,967 active CPU-hours** for a million years. The [allocation note](../../ZOHAR.md)
explains the three original timings, the two repeats and the longer checks.

## Reproduce a line of the allocation note

1. Press **Reset estimates**. Expand **Show the calculation and assumptions**
   to see all four products in CPU-seconds. The total is 35,881,907 seconds,
   or 9,967.196 CPU-hours. The first line of the table uses the 25-year timer on the
   first task, so it has no replay in it. The next line covers the other
   nine start offsets in each 250 years of the model.
2. Set the allowance to 25% and keep 128 proof workers. Active CPU work grows to
   **12,459 hours**. That is the sum of computation time across all processes.
3. Choose **Measured elapsed time**. The scheduled tasks now take as long as
   they did on the pilot host, including observed waits. With **After the forecast wait**
   the model charges **14,027 core-hours**. Choosing **At the same time**
   increases that to **16,241**. The CPU work is the same.
4. Switch to **First repeat** or **Clean rebuild**. In each case all three
   pilot rates change together. For a target node, use the
   [calibration commands](../../formal/README.md#reproduce-the-three-timings)
   to replace them with actual measurements.

The starting inventory is the historical 200,000 years of generated inputs.
Changing it affects the work of the serial generator. The production
kit needs files through the frame change at 150,000 before it can
launch any proof stage. Choose **Generate all inputs** when starting
from just the Git checkout. At the original CPU rates and 25% allowance,
this requires 21.38 hours of generation before production. All one million years
still require proof. The worker speed factor applies to the proof, replay and
joins. The generator factor applies to production of further checkpoints.
The graph follows twenty 50,000-year stages and assumes a single generator
core and one core per worker, with no scheduler delays or node rounding.

## What the six curves measure

Each point is an extremum over 1,000 years of recorded samples. The date
in the detail panel belongs to the sample that gave that extremum. Select
**Go to extreme** to find the block containing the global extreme for that
quantity. A line between two blocks connects statistics for readability.

* The first four curves group forty consecutive rows of the
  [direct numerical trajectory](../../reports/observations.json) per point.
  The first shows the absolute percentage departure of **reference axis
  divided by instantaneous axis** from 1. Its reciprocal gives the axis as
  a fraction of the reference. The other curves show clearance to a pair
  bound, the smallest mutual distance among the nine orbiting bodies and
  the Neptune–Pluto distance.
* The remaining curves use [the second run](../../reports/geometry.json)
  from the frame change at 150,000 through year 1,000,000. They show
  maximum absolute row sums for the moving frame and its inverse. Neither
  run encloses the trajectory between sampled dates. The
  [physical proof](../../PROOF.md) requires interval inequalities.

## Check the data

Run from the application directory. The first command needs Python 3.10+
and only the standard library. The second uses Python 3.11+, NumPy and mpmath. Keep the build records,
restored inputs and full output under the same relative paths as when
running the [two integrations](../README.md#repeat-both-long-integrations).
The verifier checks the path and digest of the starting state along with
the program and build digests. Copying just the output arrays is insufficient.

```sh
python3 -B million/view/verify.py
python3 -B million/view/verify.py --runs "$p"
```

The first command reads the embedded JSON and checks the rates and
identifiers against the actual files, validates the coverage of the
blocks and compares extrema with the summary reports. The second
also reconstructs all 1,000 direct and 850 variational blocks from
the raw arrays. It requires the same numerical results including dates
and tie breaking. New runs can have different identifiers because their
metadata include the elapsed time. The checker verifies each run against
its own files. Different floating-point results require investigation.
