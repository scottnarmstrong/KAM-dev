# SJSU HQ · Sun, Jupiter, Saturn and Uranus

**Updated 21 Dec 2026 at 11:25 UTC** · [Update history](https://github.com/scottnarmstrong/KAM-dev/commits/main/docs/SJSU.md) · [Research note](explorations/sjsu-full-validated-integration.md) · [Lean application](../applications/sjsu/validated/README.md) · [Campaign HQ](../README.md)

**Can the four bodies stay in separated orbits for a million years each way?**
For specified initial data and fixed masses, an external calculation has passed all the local tests over that interval in both the planar and spatial models. We are checking the planar calculation in Lean. The long-term goal is to reach **one billion years**.

The [sealed five-billion-year theorem](results/SJSU.md) concerns a different system. It controls the eccentricity variables of a polynomial in which the fast orbital motions have been averaged out. Here the Sun moves and all six Newtonian pair interactions remain in the equations.

## The million-year run

**20% of the two-sided interval assembled in Lean with compiler trust** · 160 of 800 blocks · **±200,000 years**

Each block covers 2,500 years. Each direction needs 400 blocks. We count a block here only once the proof has been joined to its neighbors all the way back to the epoch. This is a dated progress report, so additional isolated checks may have finished.

| What has passed | Time from the epoch | What the result depends on |
|---|---:|---|
| [Planar example built into the repository](../applications/sjsu/validated/SJSUFull/Bridge/FullSJSU.lean#L27-L38) | ±¼ year | Lean kernel, standard axioms |
| Local planar proof using [generated integer calculations](../applications/sjsu/validated/Generate.lean) | ±1,700 years | Lean kernel, standard axioms |
| Local planar proof of `SJSUSchedule.Million.test 80 = true` | ±200,000 years | Standard axioms plus 160 compiled decisions |
| Planar and inclined four-body calculations | ±1,000,000 years | External arithmetic, with [conditional Lean theorems](../applications/sjsu/validated/SJSUFull/Bridge/FullSJSU.lean#L40-L90) |
| [Sealed secular theorem](results/SJSU.md) | ±5,000,000,000 years | Lean kernel, standard axioms, averaged model |

The local proof runs use the public definitions. Their generated proof files remain outside this repository. Standard axioms means `propext`, `Classical.choice` and `Quot.sound`. A `native_decide` proof additionally trusts compiled evaluation, including Lean's compiler, the C compiler and runtime arithmetic. The [project's trust policy](DECISIONS.md#L665-L678) keeps these results separate from the sealed count. The full four-body problem has **no sealed result**.

## What stability means here

The target includes existence, uniqueness, bounds on the instantaneous heliocentric orbital elements, and a positive lower bound on every pairwise distance **throughout the interval**. The orbit also satisfies the barycentric Newton equations. See the [definition of the four-body conclusion](../applications/sjsu/validated/SJSUFull/Bridge/BarycentricResult.lean).

| Planet | Semimajor axis in AU | Eccentricity | Minimum distance to the Sun in AU |
|---|---:|---:|---:|
| Jupiter | 5.19–5.22 | 0.025–0.064 | 4.85784 |
| Saturn | 9.49–9.62 | 0.005–0.092 | 8.61692 |
| Uranus | 19.07–19.36 | 0.001–0.069 | 17.75417 |

These million-year bounds leave at least **3.06284 AU** between the radial ranges of Jupiter and Saturn, and **7.24913 AU** between those of Saturn and Uranus. They use velocities relative to the Sun. The [choice of velocity](explorations/sjsu-full-validated-integration.md#two-choices-of-orbital-elements) matters when comparing with the project's Kepler variables.

**The size of the initial region matters as much as the duration.** The planar calculation uses the [Table 1 data](https://arxiv.org/pdf/1010.2609#page=6) with the project's Poincaré interpretation. The inclined example starts from separate [JPL data](explorations/sjsu-full-validated-integration.md#scope-and-status). The following radii are half-widths in every indicated coordinate.

| External calculation | Radius | Duration each way |
|---|---:|---:|
| Planar, canonical coordinates | $10^{-7}$ | 1,000 years |
| Planar, physical coordinates, linear method being checked in Lean | $10^{-21}$ | 1,000,000 years |
| Planar, physical coordinates, quadratic method | $10^{-15}$ | 1,000,000 years |
| Spatial, physical coordinates | $5\cdot10^{-22}$ | 1,000,000 years |

Physical coordinates are positions in AU and velocities in AU/year. Canonical coordinates use the repository's scaled positions and momenta. The million-year boxes are extremely small. The results apply to the stated mathematical models. They give no guarantee for observational uncertainties, changes in the masses, other planets or relativistic corrections.

## What is formalized in Lean

The [opt-in application](../applications/sjsu/validated/README.md) proves the analysis relating a finite collection of integer or rational tests to the continuous equations. The main remaining question for the planar linear calculation can be stated in one line.

```lean
SJSUSchedule.Million.test 400 = true
```

1. [Input](../applications/sjsu/validated/SJSUFull/Schedule/Input.lean) fixes the two numerical tables. They propose a state and a basis at each boundary. No accuracy is assumed.
2. [The equivalence `iff_blocks`](../applications/sjsu/validated/SJSUFull/Schedule/Confinement.lean#L23-L35) reduces this equality to 800 independent tests. Each checks 10,000 quarter-year intervals and the join to the next prescribed state.
3. [The orbit theorems](../applications/sjsu/validated/SJSUFull/Schedule/Confinement.lean#L36-L61) convert successful tests into confinement for the center and small initial boxes, with a no-crossing conclusion. These implications use only the standard axioms. The local run above has established the equality through 80 blocks per direction.
4. [The quadratic argument](../applications/sjsu/validated/SJSUFull/Quadratic/Application.lean) and [the spatial result](../applications/sjsu/validated/SJSUFull/Bridge/FullSJSU.lean#L78-L90) have their own numerical premises. A successful planar linear run does not discharge either of them.

For the proof statements and the reproduction commands, start with the [application guide](../applications/sjsu/validated/README.md). [Audit.lean](../applications/sjsu/validated/Audit.lean) lists the declarations whose axioms are inspected. Jaume's [native checking experiment on the secular model](../README.md#L245-L266) motivated the separation between a kernel proof of the method and faster evaluation of the arithmetic.

## Why direct integration now looks plausible

The [original plan](explorations/sjsu-full-research-plan.md) identified a problem with direct integration. Nearby planets acquire different phases. Enclosing a tilted, elongated set in a new coordinate box at every step can make the estimated error grow much faster than the true error.

Write the error as $F(t)w(t)$ and evolve the columns of $F$ with the variational equation. For exact linearized motion, **$w$ stays constant**. This lets us account separately for errors in the orbit, errors in the matrix, the mismatch at block boundaries and nonlinear terms. The calculation bounds the residuals of the approximating polynomials throughout each quarter year and checks the inverse matrix at each vertex.

Choosing the initial directions for the entire time interval is crucial. In the million-year runs the maximum absolute row sum of the frame stayed below 3.81 and that of its approximate inverse below 8.67 million. An external comparison in the ten-million-year forward calculation found that even the best diagonal rescaling of the earlier basis gives a product of the two bounds over 70 times larger than refitting the directions. See the [moving-basis derivation](explorations/sjsu-full-validated-integration.md#the-estimate-that-makes-the-calculation-possible).

## Outlook

| Target | Evidence in hand | Next test |
|---|---|---|
| **1 million years** | External checks passed in both directions for two models. The planar Lean run is in progress. | Assemble all 800 block proofs and inspect the axioms of the resulting four-body statements. Continue replacing compiler decisions with kernel proofs. |
| **10 million years** | The external planar run passed forward at physical radius $2\cdot10^{-24}$. The backward run has passed through −5,775,000 years. | Finish the reverse direction, check the combined error bounds and measure the cost of the higher-precision Lean checks. |
| **100 million years** | In a numerical pilot, the product of the two sampled norm bounds divided by the duration in years was 19.4 at 100 million years. Refitting at 200 million years gave 19.9. Both are forward estimates. | Test the unsampled intervals, inverse residuals and nonlinear error bounds. Measure how well parallel work scales. |
| **1 billion years** | [Conditional forward Lean statement](../applications/sjsu/validated/SJSUFull/Bridge/FullSJSU.lean#L66-L76), short high-precision trials and exploratory trajectories. | Find an adequate basis, generate compatible checkpoints and validate the full trajectory. This remains open. |

A cluster can check different blocks concurrently once the checkpoints are available. Generating compatible checkpoints is a separate problem. A trial over 100,000 years in each direction corrected 40 proposed blocks in two passes and passed the endpoint tolerances. The number of passes needed over much longer intervals is still unknown.

## Milestones

- **21 Dec 2026, 11:19 UTC** · Joined 80 blocks in each direction and checked the result against the literal inputs on `main`.
- **21 Dec 2026, 09:50 UTC** · [Published the checkpoint tables and Lean block composition](https://github.com/scottnarmstrong/KAM-dev/commit/761e36917b18621c368dc3e831d8870589c9d4ae).
- **21 Dec 2026, 03:15 UTC** · [Added the quadratic argument and Kepler bounds](https://github.com/scottnarmstrong/KAM-dev/commit/1b847f93e91ee339b9d4caa42fc7fb84086c8835).
- **20 Dec 2026** · [Proved the bridge to the equations of motion](https://github.com/scottnarmstrong/KAM-dev/commit/a9920dffaf2e006c46ef2af3f505288db31a62ab) and [published the first research note](https://github.com/scottnarmstrong/KAM-dev/commit/4d30b80c4b14ccc99c8a81bfb32f96e318344c54).
- **7 Nov 2026** · [Sealed the secular theorem](results/SJSU.md).

This page records dated milestones. The technical note gives the details of individual experiments and may describe an earlier run.
