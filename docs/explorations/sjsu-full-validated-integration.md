# Following the full SJSU orbit in a moving basis

Research note, 20 December 2026. Project baseline `b6af80d73`. The [opt-in Lean application](../../applications/sjsu/validated/README.md) contains proofs and worked examples. The external trajectory checker and long traces are outside KAM-dev. The project's frozen statements and trust policy are unchanged.

## Why reconsider direct integration?

The [research plan, §3.7](sjsu-full-research-plan.md) set aside direct integration because of shear, repeated enclosure of the trajectory in boxes and the cost of formal verification. The [subsequent tests](sjsu-full-gates.md) also found large retained resonant terms in the averaging approach. For example, charging the reported sampled rate of $9.7\cdot10^{-10}$ per year for $\Lambda_U$ over a million years would cost $9.7\cdot10^{-4}$, about 19 times the proposed allowance of $5\cdot10^{-5}$. This illustrates the cost of an absolute bound. It gives no evidence for a drift of that size.

For a **specified initial state** we can follow the unaveraged orbit and transport a basis $F(t)$ with the variational equation. Write the error as $F(t)w(t)$. In the exact linearized dynamics **the coordinates $w$ stay constant**. We pay for the defects of the approximate orbit and basis, the mismatch at the joins and the nonlinear remainder. The physical resonances are all present in the trajectory. No division by a small frequency combination is required.

The question becomes quantitative. Can one initial basis keep both the transported matrix and its inverse small enough over the whole interval? The external checks below passed for one million years in both time directions in each of two four-body models. For a substantially larger initial region the nonlinear remainder becomes the main obstacle. A separate thousand-year experiment addresses the cube in the [original proposal](sjsu-full-problem-scope.md).

## Scope and status

For each orbit the target is existence, uniqueness, disjoint radial annuli and bounds on the instantaneous heliocentric osculating semimajor axes and eccentricities, at **every real time** in the stated interval. The Sun moves. Jupiter, Saturn and Uranus interact with it and with one another. The masses are fixed. The calculation does not address the other planets, relativistic corrections, observational uncertainty, quasiperiodicity or asymptotic stability.

The [Lean statements](../../applications/sjsu/validated/SJSUFull/Bridge/FullSJSU.lean) prove the analytic implication from finite local tests for the linear method. This includes a translation to the project's moving-Sun equations, osculating elements and barycentric formulation. The end-to-end planar kernel proof covers one quarter year each way, with a starting radius of $10^{-22}$ in physical Cartesian coordinates. For one million years, Lean also checks the reduction of the 400 block summaries in each direction. The numerical evidence for every step at that horizon comes from external runs. The wide-cube argument has additional external interval calculations. A separate local experiment checks 2,500 years each way with compiler trust, as described below. The [D77 distinction](../DECISIONS.md#L665-L680) applies. No full-system run has been sealed.

The published [secular result](../results/SJSU.md) remains a different statement. It confines a box in six secular variables for five billion years for an explicit averaged polynomial. Its eccentricity proxy uses the reference actions. The following calculations use the physical relative velocities.

| External calculation | Radius in each initial coordinate | Interval in years from the epoch |
|---|---|---|
| Planar Table 1, canonical cube | $10^{-7}$ in project $(q,p)$ units | $[-1000,1000]$ |
| Planar Table 1, physical Cartesian cube | $10^{-21}$ in AU and AU/year | $[-10^6,10^6]$ |
| Spatial JPL example, physical Cartesian cube | $5\cdot10^{-22}$ in AU and AU/year | $[-10^6,10^6]$ |

The million-year calculations require extremely small starting boxes. The larger canonical cube has been checked for 1,000 years each way.

For the first two rows take the exact printed decimals of [Sansottera, Locatelli and Giorgilli, Table 1](https://arxiv.org/pdf/1010.2609#page=6) with the [project’s Poincaré reading](../../applications/sjsu/scripts/nbody.py). Set $c_i=m_i/m_0$, with reciprocals 1047.355, 3498.5 and 22902.98, and $\kappa=Gm_0=4\pi^2$ in AU and years. If $b_i$ is barycentric planetary velocity, the Kepler velocity from the table is $(1+c_i)b_i$. The physical velocity is $v_i=b_i+\sum_j c_j b_j$. In project units set $\mu=c_J$, $\nu_i=c_i/\mu$, $p_i=\nu_i b_i/(2\pi)$ and use time $2\pi t$. The wide calculation covers the canonical cube about this exact center and also about the center rounded to 26 decimal places. The conversion of the exact Table 1 data matters at the smaller radii. Simply rounding them to binary64 first can move the center outside the box.

The spatial row uses separate data. Take [JPL Horizons](https://ssd.jpl.nasa.gov/horizons/manual.html) DE441 geometric Sun-relative vectors of the three planetary system barycenters (targets 5, 6, 7) at JD 2440400.5 TDB in the ecliptic of J2000, with [DE440 gravitational parameters](https://ssd.jpl.nasa.gov/astro_par.html). The printed data define the example. There is no assertion that the starting box contains the actual system.

## The estimate that makes the calculation possible

Let $q_i$ be the position of planet $i$ relative to the Sun and $v_i=\dot q_i$. Subtract the Sun's acceleration. Writing $g(x)=\kappa x/|x|^3$ gives

$$
\ddot q_i=A_i(q)=-g(q_i)-\sum_j c_j g(q_j)-\sum_{j\ne i}c_j g(q_i-q_j).
$$

On a step of length $h=1/4$ year, use polynomials $X$ for the positions and $Y$ for the position rows of the transported matrix. At the nodes let $\bar x_j$ be the stored state and $F_j$ the stored square matrix of position and velocity variations. There are 12 state coordinates in the plane and 18 in space. Write

$$
x(t_j)-\bar x_j=F_j w_j .
$$

For intuition, take the simple shear $(a,\theta)\mapsto(a,\theta+ta)$ over $0\le t\le T$. Start the variational equation with columns $(1/T,0)$ and $(0,1)$. The transported first column is $(1/T,t/T)$, bounded throughout the interval, and the inverse has size of order $T$. The choice of the initial columns matters.

Suppose now that the solution and the variational equation along it are computed exactly. The variational propagator from one node to the next is $F_{j+1}F_j^{-1}$. Expressed in the two successive bases it is the identity. Naively multiplying norms at every step loses this cancellation. It is also important to keep the specified initial data. No nearby, unspecified shadowing orbit can replace them.

For the computation, let $E$ and $D$ bound $\lVert X''-A(X)\rVert$ and $\lVert Y''-A'(X)Y\rVert$ on the whole step. Use the maximum norm and maximum absolute row sum. Write $B$ and $C$ for bounds on $\lVert F_j\rVert$ and $\lVert F_j^{-1}\rVert$ at the nodes. In the planar case the local force Lipschitz bound is 2 and its Taylor remainder is at most the squared position error. These constants use solar distances above 4.4 AU and pair distances above 2.2 AU throughout a 0.01 AU neighborhood of the position polynomial.

If $\lVert w_j\rVert\le r$, two integrations give a position error at most

$$
\ell_B(r)=\frac{(1+h)Br+h^2 E/2}{1-h^2}
$$

as long as this is below 0.01. Now subtract $Yw_j$ from the position error before estimating its equation. The remainder has zero initial position and velocity. Its forcing is at most $E+Dr+\ell_B(r)^2$, apart from the same Lipschitz term. A second double integration and conversion at the endpoint give

$$
\lVert w_{j+1}\rVert\le r+
 C\left[\frac{h}{1-h^2}\left(E+Dr+\ell_B(r)^2\right)+2u+2K\sigma r\right].
$$

Here $K$ is the state dimension and $u,\sigma$ are the grids for the state and the variation. The last two terms cover rounding at the joins. For the spatial case use $2\ell_B(r)^2$ in place of $\ell_B(r)^2$. Crucially, the **leading term is just $r$**. Even a modest constant greater than one there would spoil a four-million-step bound.

The increment $\Delta_j(r)$ is a quadratic polynomial with nonnegative coefficients. Take $R$ bounding $\lVert F_0^{-1}\rVert(\rho+u)$ for physical radius $\rho$. Set $\beta_j=\Delta_j(R)/R$ and test $\sum_j\beta_j\le0.9$ and $\ell_6(10R)<0.01$, with $B\le6$. For $d_j=1-\sum_{k\lt j}\beta_k$ one has

$$
\frac{R}{d_j}+\Delta_j(R/d_j)
\le \frac{R}{d_j}+\frac{R\beta_j}{d_j^2}
\le \frac{R}{d_{j+1}}.
$$

Induction gives a bound of $10R$ at every vertex. The observed block norms make this test sharper than using the same two global constants everywhere.

## Choosing the basis and checking the steps

1. **Fit one basis to the whole time interval.** Run an inexpensive tangent pilot in each direction and vertically stack its sampled matrices. A singular value decomposition gives the right singular vectors of this stack. Weight them by regularized inverse singular values to shrink the directions that shear most. Then scale each column so the corresponding row of the inverse has the same maximum over the sampled history. Round the initial matrix to dyadic numbers. The pilot only proposes the initial basis.
2. **Check the equations on the full step.** The million-year calculations use degree 74 for position and 44 for the position variation, with 160 and 96 fractional bits. On each edge use a polynomial $S$ for the squared distance, $W$ for $\kappa S^{-3/2}$ and $J$ for the force derivative. Check the residuals of $2SW'+3S'W=0$ and $SJ=W(SI-3xx^\top)$, including the initial algebraic test on $W$. Bound a polynomial on the whole step by the sum of absolute coefficients weighted by $h^n$. Include product rounding and high-degree tails. The planar bounds used in the recurrence are $E=2\cdot10^{-32}$ and $D=2\cdot10^{-16}$. The spatial calculation uses the same $E$ and $D=4\cdot10^{-16}$.
3. **Check the inverse at every vertex.** A floating inverse is only a proposal. Round it to $P_0$ and test the residual of $I-P_0F$ by integer arithmetic, with allowance for narrowing $F$. Apply the Neumann bound. Repeat at every quarter year. No extrapolation from the pilot enters this check.
4. **Return to physical elements.** At vertices use $1/a_i=2/|q_i|-|v_i|^2/\gamma_i$ and $e_i^2=1-|q_i\times v_i|^2/(\gamma_i a_i)$, with $\gamma_i=\kappa(1+c_i)$. Between vertices differentiate the two-body energy and eccentricity vector. The central force cancels and the residual perturbations bound the variation. A first-exit argument makes the resulting annular bounds continuous in time.

## What the external checks found

Each million-year direction used four million steps, bundled into 400 blocks of 2,500 years. The bounds on the norms and the comparison come from the traces and are rounded upwards. The comparison column uses the radii in the first table. Its acceptance threshold is 0.9.

| Model | Direction | $B$ | $C/10^6$ | Comparison | CPU hours |
|---|---|---:|---:|---:|---:|
| Planar | forward | 3.361 | 8.612 | 0.469 | 0.78 |
| Planar | backward | 3.802 | 8.567 | 0.523 | 0.80 |
| Spatial | forward | 3.263 | 8.628 | 0.465 | 1.09 |
| Spatial | backward | 3.758 | 8.664 | 0.544 | 1.21 |

CPU times are approximate for a single worker, excluding the pilot, independent replay and formal checking. The size of $C$ is significant. The error basis can stay small because some initial columns are very short. The calculation pays for this through the inverse in both the entrance estimate and every defect. The same data, with a separate estimate for sensitivity, bound the true Cartesian flow derivative on the central planar orbit at $+10^6$ years. Its row-sum norm lies between 4.961 million and 5.003 million. There is substantial shear.

Both million-year examples fit the following common bounds.

| Planet | Physical semimajor axis (AU) | Eccentricity |
|---|---|---|
| Jupiter | [5.19, 5.22] | [0.025, 0.064] |
| Saturn | [9.49, 9.62] | [0.005, 0.092] |
| Uranus | [19.07, 19.36] | [0.001, 0.069] |

The minimum Sun–planet distance is at least 4.85784 AU. Subtracting the inner apocenter bound from the outer pericenter bound gives at least 3.06284 AU for Jupiter–Saturn and 7.24913 AU for Saturn–Uranus.

Do not reuse the secular numerical endpoints for physical eccentricity. For example, on the full planar run at $+577072$ years Jupiter has $e_J\in[0.0259920,0.0259921]$. At $-17500$ years Saturn has $e_S\in[0.0853437,0.0853438]$. At $-500000$ years Uranus has $e_U\in[0.0039403,0.0039404]$. Each lies outside the corresponding interval for the secular proxy. This leaves the polynomial theorem intact.

## Why the larger cube needs a second idea

For the proposed $10^{-7}$ canonical cube, a small change of period produces a large change in position even in the Kepler problem. For the nonlinear estimate use differences in $(\log a,\mathbf e,\lambda)$ for the Poincaré elements, where $\mathbf e$ is the eccentricity vector and $\lambda$ is lifted mean longitude. Transform the Cartesian variational frame by the derivative of this map along the central orbit. The Kepler part of the new differential equation changes only the longitude. This substantially reduces the cost of the quadratic remainder.

There is a second cancellation. Write $G_j$ for the frame after this change of coordinates. An error introduced at vertex $l$ contributes to vertex $j$ through $G_jG_l^{-1}$. Taking absolute values before multiplying loses the difference of the two phase shears. Group the source times in intervals of 40 years and choose a reference vertex $p$ near each midpoint. Form the two products $G_jG_p^{-1}$ and $G_pG_l^{-1}$ **before** taking absolute values. This retains much of the cancellation without a separate product for every pair of times. The initial estimate lost control at about 600 years. The grouped estimate reached 1,000 years both ways. The extra calculation used outward binary64 intervals. GCC and Clang gave identical records, including the widths, in about 11 CPU seconds per compiler for both directions together.

| Planet | Physical axis (AU) | Physical eccentricity | LP `keplerAxis` (AU) | Norm of LP `keplerEccVector` |
|---|---|---|---|---|
| Jupiter | [5.200, 5.206] | [0.045, 0.051] | [5.1933, 5.2015] | [0.0449, 0.0519] |
| Saturn | [9.507, 9.599] | [0.046, 0.064] | [9.5324, 9.5715] | [0.0484, 0.0612] |
| Uranus | [19.098, 19.329] | [0.040, 0.054] | [19.1918, 19.2369] | [0.0449, 0.0496] |

The physical columns give a Jupiter–Saturn distance above 3.427 AU. The last two columns correspond to the [literal proposed statement](sjsu-full-problem-scope.md). They use $b_i$ and $\kappa$ instead of $v_i$ and $\kappa(1+c_i)$. A choice of observable matters even for the short theorem. On the central orbit the physical Uranus axis goes below 19.108 AU during years 550–600 and above 19.319 AU during years 700–750. A symmetric relative interval covering both requires a half-width greater than 0.549%. The proposed 0.4% half-width is too small for the physical axis.

## Checking the planar calculation in Lean

Jaume's [experiment on the secular model](../../README.md#L243-L264) suggests a useful division of labor. Prove once that any accepted data imply the dynamical conclusion. Then choose how to check the arithmetic, keeping track of which components have to be trusted. The full-system implementation here was developed independently. It uses a moving basis and residuals along the trajectory. The secular calculation uses near-integrals on a torus neighborhood.

The [sequential version](../../applications/sjsu/validated/SJSUFull/Taylor/Analysis.lean) reduces the planar center theorem to `SJSUTaylor.verifyBoth 4000000 = true`. Starting with two small matrices, Lean generates and tests one pair of polynomials at a time. It checks products by evaluating at a large power of two. A [proved integer identity](../../applications/sjsu/validated/SJSUFull/Replay/Score.lean) sums the absolute values of the coefficients with the quarter-year weights. There is no need to store the roughly 800 GB of uncompressed step records. The generator's accuracy is not a hypothesis. If a candidate polynomial is poor, the test can fail.

A separate local experiment used `native_decide` on all 10,000 steps each way through **2,500 years**. Lean derived the four-body conclusions for the exact planar center, the physical box of radius $10^{-21}$ and the canonical box of radius $7\cdot10^{-24}$ about the [specified anchor](../../applications/sjsu/validated/SJSUFull/Analysis/PlanarData.lean). Each proof uses two extra compiler-generated axioms, one per direction. It trusts the Lean and C compilers and the runtime arithmetic. The two checks took about 651 and 660 CPU seconds. At that rate, eight million steps would cost about 146 CPU hours, before overhead and independent replication. This is a timing estimate for this implementation. The quarter-year proof on `main` uses only the standard axioms.

The [second version](../../applications/sjsu/validated/SJSUFull/Taylor/Parallel.lean) lets 800 independent jobs start at prescribed checkpoints, each 2,592 bytes, about 2.1 MB for both sequences including endpoints. Simply assuming that neighboring jobs agree would leave a hole in the proof. Instead, the [last step](../../applications/sjsu/validated/SJSUFull/Replay/Checkpoints.lean) checks the next prescribed state and frame and compares them with the computed endpoint. The allowed differences are at most $2^{-104}$ per state coordinate and $2^{-40}$ per matrix entry. [The comparison proof](../../applications/sjsu/validated/SJSUFull/Replay/Charges.lean) charges at most 400 such discrepancies per direction. Testing the first interval of all 800 blocks succeeded in a local native run. This samples one step in 10,000. The implication `parallel_million` still requires every check in every block.

## Is a billion years plausible?

There is a concrete conditional calculation. Suppose that a single appropriately scaled basis on a time interval of length $T$ years has $B=O(1)$ and $C=O(T)$. The quadratic cost over $O(T)$ steps is $O(T^2 R^2)$. Keeping this small compared with $R$ suggests $R=O(T^{-2})$ and physical starting radius $O(T^{-3})$. The corresponding state and variation defect targets scale as $T^{-4}$ and $T^{-2}$. These are sufficient scales for this particular estimate.

A prototype with 224 state and 104 variation fractional bits, degrees 94 and 57, targets $E=2\cdot10^{-44}$ and $D=2\cdot10^{-22}$. A separate uniform scalar comparison, with a rationally checked ratio below 0.996 and a maximum growth factor of 101, works for a billion years with $B\le6$, $C\le1.2\cdot10^{10}$ and a planar physical radius of $10^{-31}$. Only the first 2,500 years each way have been run at this precision. Those runs use rescaled million-year frames to test the arithmetic near the initial time. Extrapolating those timings gives roughly 3,500 CPU hours for one pass in both directions. Generating the trajectory is sequential within each direction. Once the starting records exist, individual blocks can be checked independently and their shared endpoints compared exactly.

A separate, unvalidated one-year-step fourth-order splitting pilot reached a billion years in each direction. Refitting one basis to the sampled history gave $BC/T$ of about 32 forward and 33 backward. These are sparse samples of a floating calculation. The relative error in the invariant skew form grew to 0.455 and 0.346, respectively. Reducing the step to half a year in a shorter trial changed the sampled conditioning. These figures support testing the approach at intermediate horizons. They do not establish the needed bounds at a billion years.

## Proposed next work

1. **Run the independent Lean blocks.** Start by covering an uninterrupted prefix in both directions. Require the exact same checkpoint functions in the assembly proof. Check the dependencies of each conclusion and publish any compiler-dependent proof only under a clearly stated trust policy.
2. **Measure kernel checking of the new integer tests.** The Fourier multiplication benchmarks measured a different operation. A long proof with only the standard axioms still needs a much cheaper way of checking the local tests. Compare the cost of checking proposed records with the cost of generating them again.
3. **Test conditioning over successive decades of time.** Use high-accuracy trajectories for basis selection. At each horizon record the worst frame, inverse and accumulated comparison, and the complete trajectory checks. If conditioning grows rapidly, more precision alone may not recover the estimate at the desired radius.
4. **Keep the large-region question separate.** A wider family over a million years will need further control of the nonlinear terms or a different argument. For an averaging proof, verify divisors on the transformed action domain and include the inverse change to physical observables. A pointwise estimate of the full pulled-back bracket, with all retained terms included, is a useful early test.

The first useful decision is which combination of horizon, starting radius and proof standard to pursue. The new evidence changes the cost of following a specified orbit. Control of a large region of initial conditions for a million years remains open.
