# Kepler-47 in Lean

[The physical result](../K47N/Binary.lean) describes motion of both stars and three planets under the full spatial Newtonian force. See the [source data and external analysis](../../exoplanets/kepler47/README.md). Time is in Julian years from BJD 2454965.000. The five masses and the relative state at the epoch are fixed by the exact decimal input.

## What Lean proves

**The [250-year theorem](../../reports/kepler47/K47Certified.txt) uses 500 compiled decisions over 256,000 accepted steps.** The declarations are `K47Certified.epoch` and `K47Certified.orbit`. A [fresh import](../../reports/kepler47/import.txt) succeeded without loading the evaluator. See the [printed assumptions](../../reports/kepler47/K47Certified-axioms.txt), [checkpoint hashes](../../reports/kepler47/plan.json) and [artifact hashes](../../reports/kepler47/record.json). The [timer](../../reports/kepler47/elapsed.time) gives 16,814.60 user seconds and 611.89 system seconds, about 4.84 CPU-hours. This excerpt omits the original command's machine-specific paths. These timings do not enter the ten-body estimate.

The first theorem applies at the epoch. The second applies to every initial state `x` with `‖x - K47.initial‖ ≤ 1/10^24`. This is a maximum norm on 24 coordinates relative to A, with lengths in quarter AU and speeds in quarter AU per Julian year. The inertial embedding removes the common centre of mass and momentum. `K47N.Stable` asserts existence of a differentiable solution, uniqueness on the interval, zero total centre of mass and velocity, and `K47N.Circumbinary` at every real date in that interval.

| Distance in AU | Lower bound | Upper bound |
|---|---:|---:|
| A to B | 0.077 | 0.086 |
| Stellar centre to A | | 0.024 |
| Stellar centre to B | | 0.086 |
| Stellar centre to b | 0.22 | 0.34 |
| Stellar centre to d | 0.62 | 0.78 |
| Stellar centre to c | 0.86 | 1.07 |

All six displayed inequalities or pairs of inequalities are strict. The stellar centre uses both masses at the date being considered. The theorem includes all ten pair bounds in `K47.InBands`. The more precise osculating elements in the external analysis need additional estimates.

## Five shells and transverse crossings

The [table](Table7.lean) lists all 35 source decimals separately. Lean checks the frame rotation, unit conversion, mass ratios and gravitational parameters against the rational physical model. [Shells](Shells.lean) proves that the following five intervals for distance to the binary centre hold at all dates. This argument uses only the wider formal bounds and the stellar mass ratio.

| A | B | b | d | c |
|---:|---:|---:|---:|---:|
| 0.020–0.023 | 0.057–0.063 | 0.227–0.338 | 0.627–0.773 | 0.864–1.061 |

Consequently the separation in AU between two distinct trajectories in these stellar-centred coordinates exceeds 0.034 even when the two dates are chosen independently. The [five-body theorem](../../reports/kepler47-theorem.txt) gives `K47Five.at_table` and `K47Five.nearby` for the whole interval of 250 Julian years. This [supplemental proof](../../reports/kepler47-lean.json) uses the same 500 compiled decisions and no further assumptions.

The stronger [first-year result](../../reports/kepler47-crossings-K47Survey.txt) includes the four exact counts **49, 7, 2, 1** for B relative to A and b, d, c relative to the stellar centre. [Survey](Turn/Result.lean) uses the printed input and proves the full spatial dynamics and all five shells on the same unique trajectory. The projected angular momentum is positive throughout. The finite set of real dates of positive-axis crossings has the given cardinality. Every crossing has strictly positive height derivative. Section dates use 256 times elapsed Julian years. This proof passed [one native decision and a fresh import](../../reports/kepler47-crossings-record.json). The [separate rejection tests](test-turns.py) include incorrect counts, an altered time span and wrong endpoints.

The [250-year survey](../../reports/kepler47-250-crossings/statement.txt)
proves the same stronger conclusion on all 256,000 steps. The projected
ray counts over this interval are **12,259, 1,902, 490, 302**. The first
count follows star B relative to A. The others follow planets b, d, c
in that order relative to the stellar centre. These are counts of
transverse passages of the positive ray. The initial and final phases
need not agree. The [module records](../../reports/kepler47-250-crossings/modules.json)
and [printed assumptions](../../reports/kepler47-250-crossings/assumptions.txt)
refer to one compiled decision per Julian year. The 500 decisions of
the original shell calculation are separate.

The [integer predicates](Turn/Code.lean) and [join proof](Turn/Walk.lean) bind the crossing tests to the same endpoints used in the dynamical proof. Lean bounds the [accelerations](Turn/Acceleration.lean) in the stellar frame and controls the [projection](Turn/Projection.lean) between consecutive samples. The [step lemma](Turn/Step.lean) uses the nearer endpoint for the angular momentum. The [crossing argument](Turn/Crossings.lean) proves existence and uniqueness on each counted interval. The [sum](Turn/Count.lean) is exact since no vertex is on the ray. See Section 7 of the [technical note](../../notes/kepler47.pdf).

## How the proof is checked

1. [K47](../K47/) and [K47N](../K47N/) are the specialized proofs for 24 state coordinates and all ten pair forces. Lean checks the modules directly from source. [specialize.py](specialize.py) sets the paths for the numerical tools.
2. [producer.py](producer.py) builds two **separate processes**. C++ computes candidate arcs, variational matrices and auxiliary polynomials. Rust proposes dyadic inverses, shortens polynomial tails while preserving endpoint data, and encodes the integers. Their outputs are untrusted inputs. The Lean program checks the new polynomials directly. A successful result does not assume the shortening algorithm is correct.
3. [build.py](../build.py) compiles the integer functions from Lean. [certify.py](certify.py) generates one `native_decide` proof per slice. The decision checks the packed data, including the local arithmetic, endpoint identities, inverse and accumulated time. Ordinary Lean proofs join slices, require shared endpoints and identify the initial state. The local norm and error tests are sufficient for up to 250 years. This upper limit on the implication alone gives no proof of motion.
4. [audit.py](audit.py) checks the source, dependencies, file digests, endpoint correspondence and the list of axioms. It then imports the public result into a new Lean process. The expected assumptions are `propext`, `Classical.choice`, `Quot.sound` and exactly one compiler-backed decision per leaf. A fresh import checks which assumptions remain. It does not recompute the decisions. Rebuilding in a new directory repeats them.

## Build and repeat

Use [the same Lean and Mathlib setup](../README.md#dependencies-and-cost) as for the Sun. The Kepler-47 numerical specialization uses native compiler flags and needs an x86-64 CPU with AVX-512 IFMA. Begin at `applications/planetary-stability` and set `SS9_PACKAGES` as in the solar instructions. The external calculation takes several CPU-minutes. It provides exact files for the comparison with the proposed Lean paths. The first-year Lean checks take a few more minutes. Each invocation uses a single worker.

```sh
set -eu
umask 077
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 -B exoplanets/kepler47/reproduce.py
python3 -B formal/build.py kepler
python3 -B formal/k47/producer.py
archive=$PWD/exoplanets/kepler47/results/250/run
tmp=$(mktemp -d)
echo "$tmp"
python3 -B formal/k47/certify.py "$archive" "$tmp/one" --stop 1024 --unit 256
python3 -B formal/k47/audit.py "$archive" "$tmp/one"
python3 -B formal/k47/extras.py "$archive" "$tmp/one" "$tmp/one/five"
python3 -B formal/k47/test-turns.py
python3 -B formal/k47/turns.py "$archive" "$tmp/count-one"
python3 -B formal/k47/turns.py "$archive" "$tmp/count-one" --audit
```

The first calculation uses four decision leaves. The second uses a single leaf and verifies the four counts as part of the proof. The two use separate output directories and different predicates. To recompute the full 250-year shell proof with 500 decisions, allow several CPU-hours and run

```sh
python3 -B formal/k47/certify.py "$archive" "$tmp/all" --stop 256000 --unit 512
python3 -B formal/k47/audit.py "$archive" "$tmp/all"
python3 -B formal/k47/extras.py "$archive" "$tmp/all" "$tmp/all/five"
```

For the 250-year proof that includes the crossing counts, use the same
archive. This example copies the needed sources, data and build products
to a new directory and checks their digests before and after the long run.
Allow several CPU-hours and keep temporary data on local storage.

```sh
python3 -B formal/k47/freeze-turn.py "$tmp/frozen"
(
  cd "$tmp/frozen"
  sha256sum --quiet -c sources.sha256
  mkdir "$tmp/scratch"
  args=(formal/k47/turns.py exoplanets/kepler47/results/250/run "$tmp/count" \
      --stop 256000 --unit 1024 --scratch "$tmp/scratch")
  python3 -B "${args[@]}"
  python3 -B "${args[@]}" --audit
  sha256sum --quiet -c sources.sha256
)
```

The same arguments resume a run after checking the inputs. Nonzero `--start` produces a local implication for that slice. The conclusion then says nothing about reaching it from the epoch. [freeze.py](freeze.py) and [freeze-turn.py](freeze-turn.py) can isolate a longer calculation from local rebuilds. Pass a new directory as the sole argument after building the libraries, generators and archive. Use the same external Mathlib path. Verify `sources.sha256` from the copy's root.
