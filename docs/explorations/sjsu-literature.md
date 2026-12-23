# Stability of the Sun, Jupiter, Saturn and Uranus

**Literature review · 23 December 2026**

How long can we guarantee that the three planetary orbits stay separated, with bounded semimajor axes and eccentricities, for every initial condition in a specified region? The answer depends on which equations we follow. *Full planar SJSU* here means four moving Newtonian point masses in one plane with all six pairwise interactions. A *secular* model averages over the planets’ rapid revolutions to study slower changes in the shapes and orientations of their orbits.

## What the published calculations establish

**The numerical evidence for the planar system is favorable.** [Murray and Holman (1999), *Science*](https://doi.org/10.1126/science.283.5409.1877) varied Uranus’s initial semimajor axis in surveys lasting 200 million years. When they removed Neptune and put the other planets in a common plane, the only chaos they detected occurred near the Jupiter–Uranus 7:1 resonance. [Their description of the surveys](https://arxiv.org/pdf/astro-ph/9903277#page=11) and [the planar result](https://arxiv.org/pdf/astro-ph/9903277#page=13) matter for interpreting the much-quoted 10-million-year Lyapunov time. That estimate describes how quickly nearby trajectories can diverge in the broader Jovian model. It gives no date for orbit crossing.

**The choice of planets matters.** With Neptune included, [Hayes (2008)](https://arxiv.org/abs/0708.2875) found both chaotic and nearly regular behavior over 200 million years among starting points consistent with observations at the time. This sensitivity makes it important to specify the actual initial conditions and to distinguish a planet’s position along an orbit from the size and shape of that orbit.

**Special orbits exist under additional hypotheses.** [Sansottera, Locatelli and Giorgilli (2011)](https://doi.org/10.1007/s10569-011-9375-x) constructed a numerical approximation to an elliptic torus for a planar four-body problem. They used the planetary masses but deliberately studied [different orbits](https://arxiv.org/pdf/1010.2617#page=4). The [2014 convergence theorem](https://arxiv.org/pdf/1401.6529#page=3) requires a sufficiently small perturbation and selects nonresonant frequencies. Even an exact invariant torus would protect points on that torus. Confinement of all nearby initial conditions requires a further argument. The same issue arises for the [general planetary KAM theorem](https://www.aimsciences.org/article/doi/10.3934/dcds.2013.33.3555).

**The 10-million-year estimate uses the nominal secular amplitudes.** [Sansottera, Locatelli and Giorgilli (2013)](https://doi.org/10.1016/j.matcom.2010.11.018) expanded around circular motion in a planar secular model. At their nominal scale $\rho_0=1$, the [optimal order is 16 and the estimated time is $10^7$ years](https://arxiv.org/pdf/1010.2609#page=14). Around $\rho_0=0.7$ it rises to [roughly five billion years](https://arxiv.org/pdf/1010.2609#page=16). The smaller scale changes the initial amplitudes. To estimate the uncomputed remainder the authors choose $C=2$ in [equation (21) and the discussion that follows](https://arxiv.org/pdf/1010.2609#page=13). They do not prove that this factor bounds the whole tail.

**The 10-billion-year estimate is local to a secular torus.** [Giorgilli, Locatelli and Sansottera (2017)](https://rcd.ics.org.ru/S156035471701004X/) centered their analysis on a numerically constructed quasiperiodic motion. They estimated $10^{10}$ years within a transformed action radius just below $10^{-7}$. They estimated the observational uncertainty at roughly $7\times10^{-7}$ in those variables. A radius in these action coordinates cannot be read as a distance in AU. The authors [explicitly acknowledge the lack of a rigorous computer-assisted proof](https://arxiv.org/pdf/1702.04894#page=6). They [retain the leading remainder term in equation (58)](https://arxiv.org/pdf/1702.04894#page=25) and [compare the two radii](https://arxiv.org/pdf/1702.04894#page=27). The calculation leaves open the effect of restoring the fast orbital motion over that interval.

## How the million-year certificate compares

**The distinction is the guarantee for specified data.** In the papers and preprints I checked, I found no independent result that bounds both orbital size and shape, with separation, for every point of an explicit box around the chosen Table 1 state for a million years each way under the full planar equations. This search cannot establish priority.

### The closest comparisons

**A different Solar System model.** [Zhivkov and Tounchev (2024)](https://doi.org/10.7546/giq-27-2024-81-97) report a computer-assisted 100,000-year forward stability proof for the eight planets and Pluto, combining Earth and Moon. Their [open manuscript, §5.2, equation (16)](https://arxiv.org/pdf/2206.13467#page=14), estimates the linearized flow by perturbing initial conditions and rerunning the integration. I could not identify an enclosure of the finite-difference error in that step. This observation concerns the open version. Removing planets changes the equations, so the result would not transfer automatically to SJSU.

**Related results in perturbation theory.** [Figueras and Haro (2025)](https://link.springer.com/article/10.1007/s00332-024-10109-4) numerically check KAM existence conditions for a quasiperiodic orbit of the planar Sun–Jupiter–Saturn system. Uranus is absent. [Guzzo, Caracciolo and Pinzari (2026)](https://doi.org/10.3934/dcds.2026063) sharpen general stability estimates near elliptic equilibria. Applying these estimates to concrete planetary data remains a separate calculation.

### What KAM-dev records

**Full planar equations.** The [Lean proof record](https://github.com/scottnarmstrong/KAM-dev/blob/da144960d996ea43ee4661d1c97c958f5f15e928/applications/sjsu/native/recorded/README.md) covers the project’s Poincaré interpretation of [Table 1](https://arxiv.org/pdf/1010.2609#page=6) at fixed masses. The physical box has half-width $10^{-21}$ AU per heliocentric position component and $10^{-21}$ AU/year per velocity component. It is far smaller than observational uncertainty. For **every real time** from $-10^6$ to $+10^6$ years, the [conclusions](https://github.com/scottnarmstrong/KAM-dev/blob/da144960d996ea43ee4661d1c97c958f5f15e928/docs/SJSU.md#what-stability-means-here) include existence, uniqueness, separation and the following bounds.

| Planet | Semimajor axis in AU | Eccentricity |
|:---|---:|---:|
| Jupiter | 5.19–5.22 | 0.025–0.064 |
| Saturn | 9.49–9.62 | 0.005–0.092 |
| Uranus | 19.07–19.36 | 0.001–0.069 |

The [method](https://github.com/scottnarmstrong/KAM-dev/blob/da144960d996ea43ee4661d1c97c958f5f15e928/docs/explorations/sjsu-full-validated-integration.md) transports a basis along the approximate orbit and bounds errors in both the orbit and that basis. Lean checks the mathematical deductions and joins. The [kernel replay](https://github.com/scottnarmstrong/KAM-dev/blob/da144960d996ea43ee4661d1c97c958f5f15e928/applications/sjsu/native/kernel/README.md#the-million-year-replay) retains 800 `native_decide` assumptions about compiled evaluation, one per 2,500-year block. With only Lean’s three standard axioms the calculation reaches 2,500 years each way.

**Longer horizons.** [External calculations](https://github.com/scottnarmstrong/KAM-dev/blob/da144960d996ea43ee4661d1c97c958f5f15e928/docs/explorations/sjsu-full-validated-integration.md#scope-and-status) reach $-8{,}025{,}000$ to $+10{,}000{,}000$ years at half-width $2\times10^{-24}$. [Komargodski’s billion-year simulations](https://github.com/zkomargo/KAM-dev/blob/63fc8b3b19c5d012722a7498a49209c4a8613470/docs/explorations/sjsu-full-basis-and-curvature.md) support the choice of coordinates for a future proof. The separate [five-billion-year Lean theorem](https://github.com/scottnarmstrong/KAM-dev/blob/da144960d996ea43ee4661d1c97c958f5f15e928/docs/results/SJSU.md) confines eccentricity observables of a reconstructed polynomial secular model. The full billion-year problem remains open.

*Scope of the search.* I checked journal articles, arXiv, references and OpenAlex citations of the main SJSU papers. The project results above come from public repository records.
