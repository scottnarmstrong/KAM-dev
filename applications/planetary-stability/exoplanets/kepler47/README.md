# Kepler-47, two stars and three planets

**The planets stay in three disjoint shells for 250 Julian years.** Both stars stay inside 0.062 AU of their common centre of mass. Planet b stays outside 0.278 AU. Planet d stays beyond b at every date, and planet c stays beyond d. The closest pair of planetary shells, d and c, have more than 0.20 AU between them. The estimates include all the times between the saved points.

[Open the interactive illustration](view/kepler47.html) locally in a browser. Use **Align A & b**, then switch between **Sky view** and **From above**. At the selected sample in the first year, A and b are about 0.0014 AU apart in projection and 0.2756 AU apart in space. The tracks show two years of numerical samples, one at each end of the calculation. The limits in the lower panel hold continuously for all 250 years. The projection makes no claim about the timing or visibility of a transit.

## What was computed

[Orosz et al. (2019), Table 7](https://arxiv.org/pdf/1904.07255#page=53) gives barycentric positions and velocities and all five masses at BJD 2454965.000. We take the [printed decimals](table7.txt) as exact inputs, with the [Gaussian constant](https://arxiv.org/pdf/1904.07255#page=13) $k=0.01720209895$. We retain every mass, every coordinate and all ten pair interactions in three-dimensional Newtonian gravity. See the [model](results/250/model.json) and [input conversion](binary.py). No relativistic, tidal or other corrections enter. The original paper also reports [a long numerical integration](https://arxiv.org/pdf/1904.07255#page=22) for its own choice of parameters.

The [external calculation](results/250/report/summary.json) proves the following bounds for fixed masses. The initial ball has component radius $10^{-23}$ in position and velocity relative to star A in units of $1/4$ AU and $1/4$ AU per $1461/1024$ days respectively. These perturbations are tiny compared with the astronomical uncertainties. The result concerns this mathematical model. It does not establish stability over the range of possible observed masses and orbits.

| Relative motion | Radius in AU | Osculating semimajor axis in AU | Eccentricity below | Tilt below | Crossings |
|---|---:|---:|---:|---:|---:|
| B about A | 0.0788771–0.0839835 | 0.08144241–0.08144250 | 0.028774 | 0.387° | 12,259 |
| b about the stellar centre | 0.2787457–0.2878326 | 0.2845062–0.2888515 | 0.034207 | 0.557° | 1,902 |
| d about the stellar centre | 0.6794886–0.7159731 | 0.6988778–0.6994455 | 0.028435 | 1.549° | 490 |
| c about the stellar centre | 0.9196475–1.0063696 | 0.9634927–0.9643906 | 0.046196 | 1.872° | 302 |

The stellar centre moves with A and B. For each planet, form the instantaneous Kepler elements relative to this centre using the two stellar masses and the planet's own mass. For the stellar relative orbit use the two stellar masses alone. The reference plane is the published $x,z$ plane. The tilt is the angle of the angular momentum to the negative published $y$ axis. The crossing counts refer to the positive $x$ ray in that projection. They count transverse passages, with a possible fraction of a turn at either end. Every planet remains more than 0.215 AU from either star. Every pair of planets remains more than 0.2056 AU apart.

**Even the five complete osculating ellipses stay apart.** Put the stellar centre at the origin and use the two mass-weighted copies of the relative stellar ellipse for A and B. Allow each body to occupy any point of its own ellipse, even if the ellipses are taken from different dates. The [exact bounds](results/ellipses250/exact.json) separate d and c by more than 0.1996 AU in this test. This geometric comparison makes no claim that the resulting arbitrary phases are stable initial data.

The [technical note](../../notes/kepler47.pdf) gives the estimates. There are two independent levels of verification.

* The external validator encloses the motion using 256,000 accepted steps, each covering $365.25/1024$ days. It controls 24 variational columns and polynomial errors throughout each step. [Exact rational bounds](results/250/report/exact.json) give the comparison, distance ranges, orbital elements and section counts above. [Rounded values](results/250/report/summary.json) are for reading.
* The [Lean development](../../formal/k47/README.md) proves existence, uniqueness, separation and five disjoint shells for **250 Julian years**. The [theorem for the 35 printed entries](../../reports/kepler47-theorem.txt) uses 500 `native_decide` calls with a [fresh import](../../reports/kepler47-lean.json). The Lean conclusion takes a $10^{-24}$ initial box with quarter AU as the unit of length and quarter AU per Julian year as the unit of speed. A separate [first-year proof](../../reports/kepler47-crossings-K47Survey.txt) includes positive projected angular momentum and exactly 49, 7, 2 and 1 crossings in table order. The [250-year survey](../../reports/kepler47-250-crossings/statement.txt)
  proves all four counts in the table for the Lean initial box.
  The tighter bands and orbital elements above are external results.

## Reproduce the external checks

Run in this directory with Python 3.11 or newer. The report uses rational arithmetic. Install NumPy for the tests and the frame search. Generating new polynomial data needs a little-endian x86-64 CPU with AVX-512 IFMA and a C++20 compiler. The rounded frame is included, so the search need not be repeated. The first command after setting the thread limits, [reproduce.py](reproduce.py), regenerates the 251 checkpoint files in a temporary directory, compares all files to [the archive hashes](results/250/archive.sha256) and installs them locally. Allow several CPU-minutes. A repeat invocation checks the saved files. Use `--repeat` to force a fresh integration. The Lean proof uses these checkpoints only for proposals. Architecture-specific compiler choices may affect diagnostic logs. Examine any difference before using a new archive.

```sh
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B reproduce.py
python3 -B test_binary.py
python3 -B ellipse_bounds.py
(cd results/250 && sha256sum --quiet -c archive.sha256)
python3 -B configure.py
(cd generated && sha256sum --quiet -c ../results/250/sources.sha256)
tmp=$(mktemp -d)
python3 -B report.py results/250/run results/250/input.txt --rho 1e-23 --out "$tmp/report"
cmp "$tmp/report/exact.json" results/250/report/exact.json
python3 -B replay.py results/250/run results/250/input.txt --sanitize
python3 -B audit_jets.py results/250/run 0:0 12:5 249:1023 --sanitize
```

The input tests recompute the binary and Jacobi elements of [Table 8](https://arxiv.org/pdf/1904.07255#page=54) at the initial date. Those coordinates differ from the stellar-centred quantities in the table above. The default [replay](replay.py) repeats the first and last years and compares the full states and matrices, all reported extrema and counts, and the annual files. Add `--all` for all years. The [independent tests](audit_jets.py) compare the acceleration and all 24 derivative columns with direct high-precision evaluations and check the orbital arithmetic on the selected steps. These sample checks supplement the interval proof.

For a manual comparison in a separate directory, run the underlying commands below. Allow several CPU-minutes on a single thread.

```sh
bash build.sh
tmp=$(mktemp -d)
mkdir "$tmp/run"
chrt -i 0 nice -n 19 build/run-k47 results/250/input.txt 250 1 1 "$tmp/run" > "$tmp/run/run.log" 2> "$tmp/timing.log"
python3 -B report.py "$tmp/run" results/250/input.txt --rho 1e-23 --out "$tmp/report"
cmp "$tmp/report/exact.json" results/250/report/exact.json
```

[configure.py](configure.py) specializes the [fixed-point validator](../../validate) to four relative bodies, the new epoch, physical scales and guards. [proof.py](proof.py) computes rational residual bounds and the comparison. [bands.hpp](bands.hpp) computes interval enclosures for the observables. [train.py](train.py) chooses a proposed frame by numerical conditioning. [long.py](long.py) changes the frame at a saved boundary and verifies the matrix comparison for longer intervals. All claims use the integer tests on the chosen frame. For the optional numerical frame search, compile the scout from the application root with `g++ -O3 -march=native -std=c++20 -fPIC -shared src/scout.cpp -o scout.so`. A newly chosen frame defines new proposal data.

To regenerate the standalone illustration, run `python3 -B view/export.py --collect`. This replays both sample years and checks their endpoints before embedding their coordinates. [Review notes](view/figure-notes.md) describe the checks.
