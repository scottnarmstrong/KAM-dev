# Two numerical tests for ten bodies

The [direct integration](../reports/direct.json) covers the entire million
years. The [variational calculation](../reports/variations.json) covers
years 150,000 through 1,000,000. They agree on the directions of all
3,084 changes of radial order they record on the overlap. See the
[comparison](../reports/comparison.json) for the differences at 170,001
common dates. Both tests evaluate a finite set of points. Short excursions
between them remain possible. The [Lean proof](../formal/README.md)
has to cover each interval and match the endpoints exactly.

| Method | Start and step in years | What is measured | CPU time of the integration |
|---|---|---|---|
| [Eight-stage Gauss collocation](collocation/step.cpp) | From 0 with step 1/256 | All 45 pair forces, motion in barycentric coordinates, 256,000,000 steps | [6,096.77 seconds](../reports/numerical/direct.time) |
| [Split flow](survey.cpp) | From 150,000 with step 1/128 | Motion in Jacobi coordinates plus 54 independent infinitesimal variations, 108,800,000 steps | [11,731.18 seconds](../reports/numerical/survey.time) |

These are GNU time user plus system seconds including each driver. The
first executable's own CPU clock reads 6,096.286952 seconds. Neither
duration enters the [10,000 CPU-hour estimate](../ZOHAR.md).

## What the tests measure

The [direct method](collocation/run.py) starts from the [epoch](../inputs/model.json)
and never restarts from checkpoints. Two binary64 values represent each
component. The [build](collocation/build.py) computes the Gauss nodes and
coefficients and checks moment identities. The [preflight](collocation/test.py)
solves the first implicit step independently at high precision, halves the
step and tests time reversal. The [review](collocation/review.py) checks
the clocks, recorded exchanges of radial order, annual states, extrema and
physical invariants. [Angles](collocation/angles.py) gives a separate annual
diagnostic for the Neptune–Pluto resonance. An annual sign test can miss
two crossings within a year.

The second code starts from an [integer state](seeds/later-150000.txt).
It alternates Kepler evolution and interactions with the ABA1064
coefficients in [Blanes et al., Table 3](https://arxiv.org/pdf/1208.0689#page=12).
The columns of the matrix $F$ track variations in initial data. At each
step the program estimates the largest absolute row sum of $F$ and of
its inverse. [Geometry](geometry.hpp) also records distances and orbital
quantities. At the saved checkpoints [structure.py](structure.py) checks
the symplectic form, energy and angular momentum. [test_flow.cpp](test_flow.cpp)
compares all 2,916 entries of each of three derivative matrices with fourth-order
finite differences and [tests reversibility](../reports/numerical/flow.txt).

The largest sampled inverse norm was about 562.25 million at year
963,496.296875. The checker allows 649.995 million. A
[local calculation](../reports/local-963496/) near the maximum tests
whether the proof method can handle those conditions. A successful test
starting from the sampled state does not establish that the exact solution
from the epoch reaches it.

## Repeat the short tests

Run from the application directory, the parent of this folder. Use a
C++20 compiler with AVX-512 and fused multiply-add, Python 3.11+ with
NumPy and mpmath, and extended precision for the angle check. The recorded
build used GCC 11.4. The scripts record paths relative to the application.
Keep the working directory under `build/` and use one thread. In the
example below the first run covers years 0–250, the second 150,000–150,250.

```sh
set -eu
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p build
p=$(mktemp -d "$PWD/build/sample.XXXXXXXX")
echo "$p"
python3 -B million/checkpoints.py "$p/inputs"
c=million/collocation
python3 -B "$c/build.py"
python3 -B "$c/test.py" "$p/checks" "$p/inputs/early/t250.bin"
python3 -B "$c/run.py" "$p/checks" 250 "$p/direct"
python3 -B "$c/review.py" "$p/direct" --out "$p/direct.json"
python3 -B "$c/angles.py" "$p/direct" --out "$p/angles.json"
python3 -B million/monitor.py build
python3 -B million/monitor.py run "$p/inputs/later" 150000 150250 "$p/survey" \
   --frequency 128 --inverse-stride 1 --window 1000
python3 -B million/geometry.py "$p/survey" --out "$p/geometry.json"
python3 -B million/stress.py "$p/survey" "$p/cases"
python3 -B million/stress.py "$p/survey" "$p/cases" --recheck
python3 -B million/axis_check.py "$p/survey" --out "$p/energy.json"
python3 -B million/structure.py "$p/survey" --out "$p/structure.json"

g++ -std=c++20 -O2 -march=native -Wall -Wextra million/test_flow.cpp -o "$p/test_flow"
"$p/test_flow" "$p/survey/start.txt"
python3 -B million/sample.py "$p"
```

The last command checks [four and five binary file prefixes](../reports/numerical/prefixes.json)
respectively, plus the [direct preflight](../reports/numerical/direct-tests.json)
apart from timings. Each prefix digest comes from the beginning of the
corresponding full run. Global extrema and unfinished 1,000-year windows
of the second method depend on the end date and are excluded. Both builds
and the nine file comparisons passed here. A different compiler or CPU
can change the final bits. Diagnose differences before using the output.

[Direct build metadata](../reports/numerical/direct-build.json) records
the original digest and uses relative paths for the compiler command.
The [variation build](../reports/numerical/survey-build.json) already used
relative paths. The two time logs retain the original timings with the local
project path removed. No program depends on the original output folders.

## Repeat both long integrations

These **optional** commands use several CPU-hours and several GB. Run
them in the same shell after the short tests. Use an otherwise idle
machine or an allocation. On a shared host run at idle priority.

```sh
python3 -B "$c/run.py" "$p/checks" 1000000 "$p/full"
python3 -B "$c/review.py" "$p/full" --out "$p/full.json"
python3 -B "$c/angles.py" "$p/full" --out "$p/full-angles.json"
python3 -B million/monitor.py run "$p/inputs/later" 150000 1000000 "$p/long" \
  --frequency 128 --inverse-stride 1 --window 1000
python3 -B million/geometry.py "$p/long" --out "$p/long-geometry.json"
python3 -B million/structure.py "$p/long" --out "$p/long-structure.json"
python3 -B million/axis_check.py "$p/long" --out "$p/long-energy.json"
python3 -B million/stress.py "$p/long" "$p/long-cases"
python3 -B million/stress.py "$p/long" "$p/long-cases" --recheck
python3 -B "$c/review.py" "$p/full" --survey "$p/long" --out "$p/compare.json"
```

## Compare with the external interval run

The [earlier direct comparison](../reports/overlap.json) and the
[variational comparison](../reports/numerical/survey-overlap.json) use
200,000 years of external data. For the latter use [compare.py](compare.py).
The [longer direct comparison](../reports/overlap-250000.json) extends
the first one through year 250,000. It checks all 250,001 annual states
and every component at 1,001 checkpoints spaced 250 years apart. For those
checkpoints the script forms the differences of dyadic numbers exactly
before rounding the differences to decimals. Agreement between runs
does not by itself control the exact trajectory.

After the [external run](../continuation/README.md#continue-the-external-calculation-to-250000-years)
the following commands use the annual states and integer checkpoints in
`results/`. The optional `angles.py --tape` comparison needs the separate
interval observations. The distributed seed files alone cannot reproduce
these extra comparisons.

```sh
python3 -B "$c/review.py" "$p/full" --integer 200000 --out "$p/overlap200000.json"
python3 -B "$c/review.py" "$p/full" --integer 250000 --out "$p/overlap250000.json"
```

Check the archive digests and maxima against the linked reports. A new
`result.json` can have its own digest even if the data match, because
the run records paths and elapsed time.
See the [evidence index](../reports/README.md) for what each report supports.
