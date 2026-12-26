# Following the full SJSU orbit in a moving basis

Research note, 20 December 2026. Updated 22 December 2026. Project baseline `b6af80d73`. [SJSU HQ](../SJSU.md) tracks the [Lean proofs](../../applications/sjsu/validated/README.md), the [compiled checks](../../applications/sjsu/native/README.md) and the plans for longer intervals. The original external trajectory checker and long traces are kept separately. Under [D78](../DECISIONS.md#L679-L691), compiler-assisted proofs live in this repository in an opt-in library. The frozen statements and sealed proof standard are unchanged.

> **26 December update.** [The later cluster audits](sjsu-full-basis-and-curvature.md#the-proof-jobs-on-whole-nodes)
> report ten and one hundred million years in each direction, both at physical half-width $10^{-31}$.
> [The physical comparison](../../applications/sjsu/precision/PRECISION.md) explains the initial conditions,
> the shorter-duration error budgets and the different trust levels. The original methods and timings below
> retain their experimental context.

## Why reconsider direct integration?

The [research plan, §3.7](sjsu-full-research-plan.md) set aside direct integration because of shear, repeated enclosure of the trajectory in boxes and the cost of formal verification. The [subsequent tests](sjsu-full-gates.md) also found large retained resonant terms in the averaging approach. For example, charging the reported sampled rate of $9.7\cdot10^{-10}$ per year for $\Lambda_U$ over a million years would cost $9.7\cdot10^{-4}$, about 19 times the proposed allowance of $5\cdot10^{-5}$. This illustrates the cost of an absolute bound. It gives no evidence for a drift of that size.

For a **specified initial state** we can follow the unaveraged orbit and transport a basis $F(t)$ with the variational equation. Write the error as $F(t)w(t)$. In the exact linearized dynamics **the coordinates $w$ stay constant**. We pay for the defects of the approximate orbit and basis, the mismatch at the joins and the nonlinear remainder. The physical resonances are all present in the trajectory. No division by a small frequency combination is required.

The question becomes quantitative. Can one initial basis keep both the transported matrix and its inverse small enough over the whole interval? **For a million years each way the answer is yes for a specified planar orbit.** The [completed Lean proof](../../applications/sjsu/native/recorded/Through.lean.in) covers a physical half-width of $10^{-21}$ per component at fixed masses. The orbital elements and all six pairwise separations are controlled throughout the interval. Its arithmetic uses `native_decide`. An independent run using the standard axioms alone reaches 2,500 years each way. Larger sets, longer times and a different spatial model have separate evidence below.

## Scope and status

For each orbit the target is existence, uniqueness, disjoint radial annuli and bounds on the instantaneous heliocentric osculating semimajor axes and eccentricities, at **every real time** in the stated interval. The Sun moves. Jupiter, Saturn and Uranus interact with it and with one another. The masses are fixed. The calculation does not address the other planets, relativistic corrections, observational uncertainty, quasiperiodicity or asymptotic stability.

The [Lean statements](../../applications/sjsu/validated/SJSUFull/Bridge/FullSJSU.lean) prove the analytic implication from finite local tests for the linear method. This includes a translation to the project's moving-Sun equations, osculating elements and barycentric formulation. The [recorded planar proof](../../applications/sjsu/native/recorded/README.md) discharges all the numerical premises at one million years. The kernel checks the reduction and joins. Each 2,500-year block contributes one compiler-backed assumption. The result has 800 of these in addition to `propext`, `Classical.choice` and `Quot.sound`. None of the full-system results has been sealed.

The published [secular result](../results/SJSU.md) remains a different statement. It confines a box in six secular variables for five billion years for an explicit averaged polynomial. Its eccentricity proxy uses the reference actions. The following calculations use the physical relative velocities.

| External calculation | Radius in each initial coordinate | Interval in years from the epoch |
|---|---|---|
| Planar Table 1, canonical cube | $10^{-7}$ in project $(q,p)$ units | $[-1000,1000]$ |
| Planar Table 1, physical Cartesian cube | $10^{-21}$ in AU and AU/year | $[-10^6,10^6]$ |
| Planar Table 1, quadratic method | $10^{-15}$ in AU and AU/year or $10^{-17}$ in project $(q,p)$ units | $[-10^6,10^6]$ |
| Spatial JPL example, physical Cartesian cube | $5\cdot10^{-22}$ in AU and AU/year | $[-10^6,10^6]$ |
| Planar Table 1, longer interval | $2\cdot10^{-24}$ in AU and AU/year | $[-8\,025\,000,10^7]$ |

These are results of the external calculations. The planar physical cube of radius $10^{-21}$ also has the Lean proof above. The much larger $10^{-7}$ canonical cube has been checked externally for 1,000 years each way. The $10^{-15}$ million-year calculation uses additional quadratic data.

For the planar rows take the exact printed decimals of [Sansottera, Locatelli and Giorgilli, Table 1](https://arxiv.org/pdf/1010.2609#page=6) with the [project’s Poincaré reading](../../applications/sjsu/scripts/nbody.py). Set $c_i=m_i/m_0$, with reciprocals 1047.355, 3498.5 and 22902.98, and $\kappa=Gm_0=4\pi^2$ in AU and years. If $b_i$ is barycentric planetary velocity, the Kepler velocity from the table is $(1+c_i)b_i$. The physical velocity is $v_i=b_i+\sum_j c_j b_j$. In project units set $\mu=c_J$, $\nu_i=c_i/\mu$, $p_i=\nu_i b_i/(2\pi)$ and use time $2\pi t$. The wide calculation covers the canonical cube about this exact center and also about the center rounded to 26 decimal places. The conversion of the exact Table 1 data matters at the smaller radii. Simply rounding them to binary64 first can move the center outside the box.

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

Each million-year direction used four million steps, bundled into 400 blocks of 2,500 years. The bounds on the norms and the comparison come from the traces and are rounded upwards. The comparison column uses the two physical radii for the linear method, $10^{-21}$ and $5\cdot10^{-22}$. Its acceptance threshold is 0.9.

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

## The ten-million-year test

For the same exact planar center the forward external calculation passed **40 million quarter-year intervals**. With the smaller physical radius $2\cdot10^{-24}$ the same element bands and separation estimates as at a million years still held. This includes the time between recorded endpoints. In reverse time 321 groups of ten blocks each, including their joins, passed through 8,025,000 years. We checked the global comparison on this common interval. The remaining 790 backward blocks and the full two-sided Lean proof are open.

A useful refinement was to optimize the basis after the singular value decomposition. Replace one column by itself plus a multiple of another. The inverse changes by the opposite row operation. Scale each column to control its corresponding inverse row, and choose the multiple by minimizing a combination of the maximum row sum and a high power mean of row sums over a sample. Repeat on other pairs. Use the resulting fixed dyadic matrix only as the initial value for the checked evolution. The forward pilot's sampled maximum fell from about 4.78 to 2.14 at approximately the same inverse bound. Neither the sampled maximum nor optimality of the fitting procedure is needed in the proof.

| Direction | Frame | Inverse in units of $10^7$ | Grouped ratio | Vertex error in units of $10^{-15}$ |
|---|---:|---:|---:|---:|
| Forward | 2.1905 | 8.8359 | 0.74686 | 1.0881 |

The frame and inverse columns bound the maximum absolute row sums at the vertices. The grouped ratio is the left side of the accumulated error comparison divided by the initial allowance. The test requires at most 0.9. The last column uses the finer block data. At each of the 401 common forward records the ten-million-year enclosure for the exact center lies inside the million-year one.

The [two-sided implication](../../applications/sjsu/validated/SJSUFull/Long/Conclusion.lean) uses weights for each direction. Lean verifies the [forward comparison](../../applications/sjsu/validated/SJSUFull/Long/Forward.lean) from 200 pairs of integer bounds. Each covers twenty 2,500-year blocks. The corresponding reverse bounds remain to be supplied. The [remaining hypothesis](../../applications/sjsu/validated/SJSUFull/Long/Records.lean) requires all the tests on both trajectories and the association of the bounds with the correct intervals. The canonical version uses the **exact** preimage of the center. A decimal anchor rounded to 26 places would need its own estimate at this scale.

### How much better could the basis be?

For the central solution let $U(t,s)$ denote the derivative from time $s$ to time $t$ in the given Cartesian units. For an invertible initial matrix $G$ put $Y_G(t)=U(t,0)G$ and

$$K(G)=\left(\sup_t\|Y_G(t)\|_\infty\right)\left(\sup_s\|Y_G(s)^{-1}\|_\infty\right).$$

The two suprema run over the whole interval and can occur at different times. Since $U(t,s)=Y_G(t)Y_G(s)^{-1}$, one large response to a single vector at one pair of times gives a lower bound for **every** $G$.

In the forward ten-million-year calculation I used a vector of signs at year 150,000 and one output component at year 9,882,500. Propagating the verified errors in the frame coordinates gives a lower bound of **156,589,297**. For the fitted basis, the recorded frame and inverse bounds, the accumulated defects and second derivative interpolation give a continuous upper bound of **206,532,536**. This places the fitted basis within a factor of **1.319** of optimal in this norm. A better initial basis alone has limited room to improve this particular estimate. Changing physical units, allowing time-dependent rescaling, or fitting higher variations gives a different problem.

Lean checks [the integer direction](../../applications/sjsu/validated/SJSUFull/Basis/TenForward.lean) and [the comparison](../../applications/sjsu/validated/SJSUFull/Basis/Quality.lean). Applying the latter to the exact trajectory still uses the derivative and grid estimates from the external calculation.

Keeping the million-year basis on the ten-million-year orbit is much worse. At year 9,882,500 alone, its exact frame and inverse already have a norm product above **51 billion**. Even if we let every initial column have its own constant nonzero multiplier, the product stays above **14.5 billion**, over 70 times the upper bound for the new fit. To see the obstruction, bound the absolute entries of one row of the old transported frame below by $b_j$ and the corresponding absolute row sums of its inverse below by $c_j$. A column multiplier $d_j$ multiplies the first number by $|d_j|$ and divides the second by the same amount. The product of norms must exceed or equal $\sum_j b_j c_j$. The [Lean calculation](../../applications/sjsu/validated/SJSUFull/Basis/Diagonal.lean) assumes the readings and checks the comparison. The reading bounds come from expressing the old initial basis in the new one and propagating the errors of the exact tangent map and its inverse. This is a reason to fit directions across the entire proposed interval. This conclusion concerns conditioning. The same physical orbit remains confined.

## Following the curvature for a million years

The linear argument spends most of its allowance bounding the quadratic part of the force. One can follow this term as well. Use a symmetric bilinear polynomial $Z$ and the chart

$$
q=X+Yw+Z[w,w],\qquad v=X'+Y'w+Z'[w,w].
$$

For the additional equation, test the residual of $Z''-A'(X)Z-\tfrac12 A''(X)[Y,Y]$ on the whole step. It suffices to get below $10^{-6}$ in the maximum sum of absolute values over ordered pairs in each row. The main nonlinear error is now cubic. There is also a quadratic error multiplied by this small residual.

**Choosing the initial curvature matters.** A particular solution starting at zero can grow by hundreds of thousands in the pilot. With positions and velocities stacked, add a homogeneous solution $F(t)W$. Choose the constant tensor $W$ by least squares over the same sampled history. This changes the initial chart and leaves the inhomogeneous equation unchanged for exact variations. After fitting, sampled norms were below 1.6 in both directions. The pilot chooses the coefficients. The interval calculation checks the new differential equation and bounds the actual chart.

**The coordinates have to be recovered at each join.** If the next vertex has inverse norm at most $C$ and quadratic norm at most $H$, inversion on a ball of radius $R$ has a contraction estimate $2CHR$. Check $2CHR<1$ and divide the linear-coordinate mismatch by $1-2CHR$. The [join proof](../../applications/sjsu/validated/SJSUFull/Quadratic/Meeting.lean) and [two rational tables](../../applications/sjsu/validated/SJSUFull/Quadratic/Tables.lean) carry this estimate over all four million steps in each direction.

The external calculation at the larger radius reproduced the earlier linear records in both directions. The largest observed upper bounds on $H$ were 1.579 and 2.312. The 40 groups of 25,000 years each gave $2CHR<0.413$ and a physical error at vertices below $5.06\cdot10^{-8}$ in both directions. The two runs together took about 2.76 CPU hours. It gives the same outer physical bands. The [Lean theorem](../../applications/sjsu/validated/SJSUFull/Quadratic/Application.lean) requires the full local records, including the second variation. Lean has checked the scalar tables and inversions at the epoch. Checking the trajectory itself in Lean at this radius remains open.

The two exact linear inverses at the epoch also permit more initial states than an axis-aligned cube suggests. Require the initial displacement from the stored center, projected separately in the two frames, to have maximum norm at most $10^{-8}$ in each. Reverse velocity in the backward coordinates. This is a restriction on projections, **not** a physical radius of $10^{-8}$. The kernel verifies that the two projections admit each of the following sets.

* A physical cube of radius $10^{-15}$ centered on the exact table and another about a particular [dyadic vector](../../applications/sjsu/validated/SJSUFull/Quadratic/Seeds.lean) obtained by rounding the input calculation to binary64.
* A canonical cube of radius $10^{-17}$ about the [rounded anchor](../../applications/sjsu/validated/SJSUFull/Analysis/PlanarData.lean).
* A [parallelotope](../../applications/sjsu/validated/SJSUFull/Quadratic/Directions.lean) centered on the exact table. The [determinant](../../applications/sjsu/validated/SJSUFull/Quadratic/Volume.lean) gives more than $3\cdot10^{45}$ times the volume of the tiny physical cube of radius $10^{-15}$. Some directions are very thin. This ratio has no probabilistic meaning.

A separate external interval calculation in the twelve printed elements allows each last decimal place to vary by half a unit, simultaneously, at fixed masses. The largest of the two projections is then below $4.894\cdot10^{-10}$. This covers rounding of the listed elements. The uncertainty of a physical ephemeris is a different question.

### Why the second variation matters

One might hope to recover the $10^{-15}$ physical radius for a million years just by optimizing the linear basis. There is a quantitative obstruction for the particular scalar recurrence above, even with new bounds every quarter year.

Let $B_i$ bound the frame at the left vertex, $C_i$ its inverse at the right vertex and $g$ the inverse norm at the epoch. A physical cube of radius $\rho$ requires a starting bound of at least $\rho g$ in frame coordinates. Keeping just the positive quadratic part of the error estimate in the plane requires

$$r_{i+1}\ge r_i+\frac{64}{135}B_i^2 C_i r_i^2.$$

Two times give four lower bounds on linear transport. Use transfers to each of the times from the epoch and transfers in both directions between them. Multiplying the four bounds and taking a square root gives a lower bound on the sum of **two** terms in the error calculation. We allow for the shift to the right vertex and for the transport error of the candidate frame.

For $\rho=10^{-15}$ set $y_i=r_i/(\rho g)$ and truncate each coefficient $(64/135)\rho g B_i^2 C_i$ at $1/125$. For a truncated coefficient $s_i$ the recurrence gives

$$s_i\le \frac{1}{y_i}-\frac{1}{y_{i+1}}+
\frac{\log y_{i+1}-\log y_i}{125}.$$

Under the ordinary frame and inverse guards, with the original joins and the local displacement condition, summing this upper estimate through the penultimate vertex gives at most **1.32**. Using 199 disjoint pairs of groups of steps gives lower bounds above **1.37** each way. This rules out the scalar recurrence at that radius. The second variation changes the nonlinear estimate itself.

The [Lean argument](../../applications/sjsu/validated/SJSUFull/Basis/Radius.lean) verifies the summation and the [forward](../../applications/sjsu/validated/SJSUFull/Basis/RadiusForward.lean) and [backward](../../applications/sjsu/validated/SJSUFull/Basis/RadiusBackward.lean) integer tables. Applying it still needs the [transfer inequalities](../../applications/sjsu/validated/SJSUFull/Basis/Limitation.lean) supplied here by external calculations. The obstruction says nothing adverse about stability of the equations.

### An obstruction from Newtonian scaling alone

The paired calculation used numerical lower bounds on the true variational flow. There is also a proof using an explicit family of solutions. The [Lean theorem](../../applications/sjsu/validated/SJSUFull/Shear/Ceiling.lean) gives

$$\rho < \frac{400}{T^3}$$

for the planar linear comparison, under the following hypotheses. The number of years $T\ge2000$ is an integer. The central solution satisfies the planet and mass bounds in the theorem, including the three physical element bands above. The ordinary [linear chain](../../applications/sjsu/validated/SJSUFull/Analysis/Chain.lean) has $Q=1$, frame bound at most $6$, inverse bound at most $12T$, and charges at least $\rho$ times the initial inverse bound for the starting cube. The [precision hypotheses](../../applications/sjsu/validated/SJSUFull/Shear/Precision.lean) require uniform bounds

$$E\le 2\cdot10^{-8} T^{-4},\qquad D\le 2\cdot10^{-4}T^{-2},\qquad U\le10^{-10}T^{-4},\qquad V\le10^{-6}T^{-2}.$$

Here $U,V$ bound the state and frame mismatches at joins. The initial center discrepancy must also be at most $U$.

To see where the power comes from, fix a time $a$. If $q(t)$ solves Newton's equations, so does $\lambda^2 q(a+(t-a)/\lambda^3)$ wherever defined. Differentiating at $\lambda=1$ gives the variation

$$Z_a(t)=(2q(t),-v(t))-3(t-a)(v(t),A(q(t))).$$

At $t=a$ its size is bounded. Away from $a$, Jupiter's speed gives a linear lower bound. Applying the same error argument to the center alone, with a much smaller radius, controls how much the coordinates of this variation can change in one step. The proof gives $1.01 B_i C_j\ge |i-j|/32$ for vertices at least 280 years apart, now writing $C_j$ for the inverse bound **at** vertex $j$.

Take the $T-1$ pairs of indices $i$ and $i+2T$ with $T\le i\le2T-2$. Four long transfers force a lower bound proportional to $\rho T^2$ per pair before truncation. The [summation argument](../../applications/sjsu/validated/SJSUFull/Shear/Limitation.lean) handles the truncation and excludes $\rho\ge400/T^3$. For the [three numerical choices](../../applications/sjsu/validated/SJSUFull/Shear/Examples.lean) the upper bounds are $4\cdot10^{-16}$, $4\cdot10^{-19}$ and $4\cdot10^{-25}$ respectively. The billion-year implication assumes the required central orbit bounds. The limitation concerns this scalar comparison with uniform errors. It imposes no such restriction on the true stability region or on a proof using a second variation.

## Two choices of orbital elements

The proposed target uses the Kepler elements for the unperturbed Hamiltonian. For planet $i$ the relevant velocity in project units is $p_i/\nu_i$. The physical velocity differs by the common term $\mu\sum_j p_j$. When comparing energies or eccentricity vectors, separate the planet's own term from the other two. This retains a cancellation with the change in gravitational parameter. The [comparison theorem](../../applications/sjsu/validated/SJSUFull/Kepler/Joint.lean) gives both sets of observables on the same unique orbit. Starting with the physical bands above, it proves negative Kepler energies and gives the following conservative intervals without further integration.

| Planet | `keplerAxis` (AU) | Norm of `keplerEccVector` |
|---|---|---|
| Jupiter | [5.18, 5.23] | [0.023, 0.066] |
| Saturn | [9.45, 9.66] | [0.001, 0.096] |
| Uranus | [18.96, 19.47] | [0, 0.075] |

The [componentwise statement](../../applications/sjsu/validated/SJSUFull/Kepler/NoCrossing.lean) uses the frozen definitions and includes lower bounds of 4.85784 AU for all solar distances and 3.06284 AU for all planet pairs. Its [quadratic version](../../applications/sjsu/validated/SJSUFull/Kepler/FromQuadratic.lean) specializes to either 1,000 or 1,000,000 years each way with the same $10^{-17}$ canonical radius. Both specializations require the full million-year records.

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

Jaume's [experiment on the secular model](../../README.md#compiled-checks-for-the-secular-model) suggests a useful division of labor. Prove once that any accepted data imply the dynamical conclusion. Then choose how to check the arithmetic, keeping track of which components have to be trusted. The full-system implementation here was developed independently. It uses a moving basis and residuals along the trajectory. The secular calculation uses near-integrals on a torus neighborhood.

The [sequential version](../../applications/sjsu/validated/SJSUFull/Taylor/Analysis.lean) reduces the planar center theorem to `SJSUTaylor.verifyBoth 4000000 = true`. Starting with two small matrices, Lean generates and tests one pair of polynomials at a time. It checks products by evaluating at a large power of two. A [proved integer identity](../../applications/sjsu/validated/SJSUFull/Replay/Score.lean) sums the absolute values of the coefficients with the quarter-year weights. There is no need to store the roughly 800 GB of uncompressed step records. The generator's accuracy is not a hypothesis. If a candidate polynomial is poor, the test can fail.

A separate local experiment used `native_decide` on all 10,000 steps each way through **2,500 years**. Lean derived the four-body conclusions for the exact planar center, the physical box of radius $10^{-21}$ and the canonical box of radius $7\cdot10^{-24}$ about the [specified anchor](../../applications/sjsu/validated/SJSUFull/Analysis/PlanarData.lean). Each proof uses two extra compiler-generated axioms, one per direction. It trusts the Lean and C compilers and the runtime arithmetic. The two checks took about 651 and 660 CPU seconds. At that rate, eight million steps would cost about 146 CPU hours, before overhead and independent replication. This is a timing estimate for this implementation. The quarter-year proof on `main` uses only the standard axioms.

The [second version](../../applications/sjsu/validated/SJSUFull/Taylor/Parallel.lean) lets 800 independent jobs start at prescribed checkpoints, each 2,592 bytes, about 2.1 MB for both sequences including endpoints. Simply assuming that neighboring jobs agree would leave a hole in the proof. Instead, the [last step](../../applications/sjsu/validated/SJSUFull/Replay/Checkpoints.lean) checks the next prescribed state and frame and compares them with the computed endpoint. The allowed differences are at most $2^{-104}$ per state coordinate and $2^{-40}$ per matrix entry. [The comparison proof](../../applications/sjsu/validated/SJSUFull/Replay/Charges.lean) charges at most 400 such discrepancies per direction. Testing the first interval of all 800 blocks succeeded in a local native run. This samples one step in 10,000. The implication `parallel_million` still requires every check in every block.

**Choosing the procedure separately on each block.** The [adaptive generator](../../applications/sjsu/validated/SJSUFull/Flex/Adaptive.lean) stops after sufficiently small terms and fills the remaining coefficient slots with zeros. This would be dangerous as a truncation argument. Here it only supplies a candidate to the original residual tests. A [faster variant](../../applications/sjsu/validated/SJSUFull/Columns/Proposals.lean) processes the twelve columns together as digits in large integers. The [equality of the checks](../../applications/sjsu/validated/SJSUFull/Columns/Block.lean) and [assembly theorem](../../applications/sjsu/validated/SJSUFull/Flex/Flow.lean) allow the two variants to coexist with the original generator.

[One Boolean](../../applications/sjsu/validated/SJSUFull/Schedule/Run.lean) now describes the calculation. It takes the plan, the block count and the two strings of starting values. At one million years each string encodes 401 records in 2,078,784 hexadecimal characters. Each interior record is both a target for the preceding block and the input to the next. The [proof](../../applications/sjsu/validated/SJSUFull/Schedule/Bridge.lean) works for arbitrary strings and any choice of procedure in each block. The experiment used the original procedure in the first fourteen blocks each way, the first adaptive procedure in the next two, and the packed version thereafter.

The [final Lean module](../../applications/sjsu/native/recorded/Through.lean.in) establishes `SJSUSchedule.Million.test 400 = true`. It uses both [checkpoint tables](../../applications/sjsu/validated/SJSUFull/Schedule/Input.lean), covering 400 blocks in each direction and 8,000,000 quarter-year intervals in all. It gives the center orbit and whole boxes of initial data, including the canonical half-width $7\cdot10^{-24}$, and the separation result. All nine printed axiom reports contain the same 800 compiled decisions and the three standard axioms.

The [equivalence to 800 separate decisions](../../applications/sjsu/validated/SJSUFull/Schedule/Confinement.lean) and the dynamical implications use only the standard axioms. Reconstruct the historical sources and printed axiom reports with [the recorded proof instructions](../../applications/sjsu/native/recorded/README.md). Their hashes identify the calculation. An independent check needs to rerun Lean on the data. The opt-in [proof driver](../../applications/sjsu/native/README.md) regenerates the same statement with the current module names.

The completed block checks took **63.80 CPU hours** in all, excluding engine compilation, joins and retries. The experiments combine three implementations and different loads. For example, the original 28 blocks ran the fixed-degree test. Most of the later blocks used the faster packed calculation.

**A route with only the standard axioms.** Accept proposed coefficients as large integers. Compute the derivatives, products, absolute coefficient sums and endpoint substitutions by arithmetic on many coefficients at once. The [equivalence proof](../../applications/sjsu/validated/SJSUFull/PackedInput/Step.lean) connects this computation to the same local tests. For example, take a polynomial $P$ of degree at most $n$ and an integer base $B$. As $4B\equiv1\bmod(4B-1)$,

$$
4^nP(1/4)\equiv4^nP(B)\pmod{4B-1}.
$$

With checked size bounds, [a single remainder](../../applications/sjsu/validated/SJSUFull/PackedInput/End.lean) recovers the exact endpoint integer. An incorrect proposer still has to pass all tests. The [small example](../../applications/sjsu/validated/README.md#reproducing-a-kernel-proof-from-a-clean-input) needs no external data.

The [faster kernel evaluator](../../applications/sjsu/validated/SJSUFull/Fast/Speed.lean) gets the endpoint derivative at the same time. For $n\ge1$ put $m=4B-1$ and expand $(4B)^j=(1+m)^j$. Then

$$
4^nP(B) \equiv 4^nP(1/4)+m\,4^{n-1}P'(1/4) \pmod{m^2}.
$$

With proved size bounds the first two centered digits give the two exact integers. [A separate identity](../../applications/sjsu/validated/SJSUFull/Fast/RowNorm.lean) groups the inverse residuals by row. [The equivalence proof](../../applications/sjsu/validated/SJSUFull/Fast/Result.lean) connects the whole evaluator to the same arithmetic on the proposed polynomials.

A local run with [the segmented generator](../../applications/sjsu/validated/README.md#reproducing-a-longer-proof-in-pieces) checked **2,500 years each way**. This covered all 20,000 quarter-year intervals. The six axiom reports, including the Kepler and separation conclusions, list only the three standard axioms. It uses the same narrow physical and canonical boxes as the compiler-assisted calculation. The external result for the **$10^{-7}$ canonical cube** at 1,000 years uses a different analysis. This kernel run does not verify that wider cube.

The [block replacement theorem](../../applications/sjsu/validated/SJSUFull/Replace/Block.lean) makes both proof methods usable together. A proof by explicit polynomials and a proof by running a generator establish the same assertion about prescribed endpoints. A [restart](../../applications/sjsu/validated/SJSUFull/Replace/Resume.lean) checks its first interval against the literal common vertex even if its generator stores a different internal state. Once the adjacent boundaries have been identified, it is possible to reduce compiler trust a block at a time without repeating all the other checks.

We applied this replacement to the first block in each direction in the million-year proof. Lean then obtained the same million-year confinement and separation conclusions with **798 compiled decisions**. A separate [initial-frame check](../../applications/sjsu/native/region/README.md) uses the original 800 decisions and one more. It covers a set of correlated displacements whose volume is at least $111789\cdot10^{42}$ times the volume of the small physical cube. It remains narrow in some directions.

## A Lean test for ten million years

One can also work with the same uniform bounds in every block. The price is a smaller starting box. The benefit is one integer question for each pair of successive checkpoints, with no table of measured constants. Given two sequences of proposed checkpoints `x` and `y`, the [integer condition](../../applications/sjsu/validated/SJSUFull/Ten/Run.lean) is

```lean
SJSUReplay.Ten.test x y 4000 = true
```

[The conclusion](../../applications/sjsu/validated/SJSUFull/Ten/Result.lean) includes the four-body bounds for every initial state within $10^{-25}$ in each physical coordinate, for ten million years each way. A [block](../../applications/sjsu/validated/SJSUFull/Ten/Cover.lean) consists of 10,000 quarter-year intervals. It must start from the proposed data, pass all the residual and observation tests and end within the allowed distance of the next proposal. [The proof of the error estimate](../../applications/sjsu/validated/SJSUFull/Ten/Charges.lean) pays for a larger discrepancy on the last interval of each block. This lets separate machines check neighboring blocks independently. When [joining them](../../applications/sjsu/validated/SJSUFull/Ten/Grouping.lean), the proposed checkpoint at their common boundary must match exactly.

The [examples](../../applications/sjsu/validated/SJSUFull/Ten/Examples.lean) contain eight proposed checkpoints. Locally, compiled Lean proofs passed for the first block in each direction and the forward blocks starting at 9,882,500 and 9,997,500 years. Each took between 320 and 353 CPU seconds on one worker. The [first pair](../../applications/sjsu/validated/SJSUFull/Ten/First.lean) gives ±2,500 years with two compiler decisions. The two late blocks test the arithmetic where the inverse is large. They do not establish that the exact orbit reaches those checkpoints. A complete run requires all 8,000 blocks.

The second forward block also passed. A [restart test](../../applications/sjsu/native/checkpoints/README.md#parallel-continuation-of-a-saved-prefix) supplied two more adjacent backward blocks with their own final frame. This brings the number of tested block positions to seven. The longer calculation needs one consistent choice of shared records throughout.

## Starting from other dates

An interesting consequence of the moving frame is that a checked orbit can supply many new initial-value results. Choose a quarter-year date on the orbit, add an arbitrary small perturbation to the true position and velocity at that date and ask for stability for a shorter interval in both directions. [The theorem](../../applications/sjsu/validated/SJSUFull/Shift/Family.lean) uses the **same exact central orbit** for every date. A center given to finite precision would require a separate bound on the rounding error.

A polynomial already checked in the forward direction can be [run backward](../../applications/sjsu/validated/SJSUFull/Shift/Reverse.lean) starting from its own endpoint, with velocities reversed. That endpoint may differ from the stored vertex. We [transfer the inverse bound](../../applications/sjsu/validated/SJSUFull/Shift/Near.lean) across this discrepancy and count the block boundaries again from the new starting date. This avoids a new numerical integration for each initial condition.

The [change-of-epoch theorem](../../applications/sjsu/validated/SJSUFull/Shift/Schedule.lean) applied to the million-year proof covers **6,400,002 dates**. Choose any quarter-year date from 100,000 to 900,000 years away in either direction, including the endpoints. Starting within $2\cdot10^{-22}$ per physical coordinate of the central orbit on that date gives another 100,000 years each way. This uses exactly the same 800 compiled decisions.

Under the ten-million-year integer condition above, [the corresponding conclusion](../../applications/sjsu/validated/SJSUFull/Ten/Restarts.lean) gives one million years each way, at physical radius $2.8\cdot10^{-25}$, from every quarter-year date between one and nine million years away. This would give 64,000,002 new starting dates. The times overlap and all of them refer to the same original trajectory.

## Is a billion years plausible?

**The first tenth of the billion-year plan has a [two-sided proof receipt](../../applications/sjsu/conditioning/results/proof_1e8.json).** The [billion-year tables](../../applications/sjsu/conditioning/results/tables_1e9.json) passed their proposed endpoint comparisons after five correction passes. The 100-million-year proof uses the first 40,000 blocks per side and a physical half-width of $10^{-31}$. It retains 80,000 compiled assumptions and awaits independent replay. Extending it to a billion years requires proof of the other blocks and the final assembly.

There is a concrete conditional calculation. Suppose that a single appropriately scaled basis on a time interval of length $T$ years has $B=O(1)$ and $C=O(T)$. The quadratic cost over $O(T)$ steps is $O(T^2 R^2)$. Keeping this small compared with $R$ suggests $R=O(T^{-2})$ and physical starting radius $O(T^{-3})$. The corresponding state and variation defect targets scale as $T^{-4}$ and $T^{-2}$. These are sufficient scales for this particular estimate.

A prototype with 224 state and 104 variation fractional bits, degrees 94 and 57, targets $E=2\cdot10^{-44}$ and $D=2\cdot10^{-22}$. A separate uniform scalar comparison, with a rationally checked ratio below 0.996 and a maximum growth factor of 101, works for a billion years with $B\le6$, $C\le1.2\cdot10^{10}$ and a planar physical radius of $10^{-31}$. The first timing tests cover 2,500 years each way. They use rescaled million-year frames near the initial time. Extrapolating those timings gives roughly 3,500 CPU hours for one pass in both directions. Generating the trajectory is sequential within each direction. Once the starting records exist, individual blocks can be checked independently and their shared endpoints compared exactly.

The [uniform implication](../../applications/sjsu/validated/SJSUFull/Long/Design.lean) and [majorant calculation](../../applications/sjsu/validated/SJSUFull/Long/Majorants.lean) now have Lean proofs. I tested two ways to reduce the cost of the missing arithmetic.

* **Change the polynomial variable.** Put $s=t/2$ from the left endpoint of each step. The new endpoint is $s=1/8$, the initial derivative is $2v$ and $q_{ss}=4A(q)$. Divide the endpoint derivative by two to return to physical coordinates. The frame obeys the corresponding rescaled variational equation. Try shorter polynomials and recompute the full step on failure. In a 20,000-interval trial, 18,758 short candidates passed and 1,242 needed the original calculation. All physical endpoints still had to pass. In matched timing tests, this took 3.58 milliseconds per year against 7.10 for the original scheme. At that rate the two directions together would take about 1,990 CPU hours. This is an extrapolation from near the epoch. The [Lean proof](../../applications/sjsu/validated/SJSUFull/Scaled/Choices.lean) allows either set of rational tests on each interval.
* **Solve for the starting records in parallel.** A cheaper serial calculation proposes the trajectory. Each 2,500-year block supplies an endpoint and an estimate of its derivative. A triangular linear solve corrects the starts. The actual tests bound all the remaining endpoint discrepancies. On 40 blocks each way, two corrections were enough for both the [uniform and sparse join estimates](../../applications/sjsu/validated/SJSUFull/Long/Match.lean). The runs were serial tests of the method. Convergence on 400,000 blocks each way is open. The timing estimate above excludes these corrections, basis selection, independent replay and formal checking.

A separate, unvalidated one-year-step fourth-order splitting pilot reached a billion years in each direction. Refitting one basis to the sampled history gave $BC/T$ of about 32 forward and 33 backward. These are sparse samples of a floating calculation. The relative error in the invariant skew form grew to 0.455 and 0.346, respectively. Reducing the step to half a year in a shorter trial changed the sampled conditioning. These figures support testing the approach at intermediate horizons. They do not establish the needed bounds at a billion years.

A second pilot uses a quarter-year Taylor method with 96 fractional bits for the low-order trajectory coefficients. Over the first ten million years, at all 4,001 shared times, the maximum difference in a position component from the more accurate calculation was below $3.55\cdot10^{-13}$ AU. The pilot reached 100 million years forward. The maximum row sum of the initial choice of transported basis exceeded 42. A new basis fitted to the entire interval, tested in a fresh propagation, gave sampled maxima below 2.43 for the frame and $8.01\cdot10^8$ for its inverse. The product divided by the horizon was about 19.4.

The two calculations gave identical positions and velocities at all 7,601 samples. They differed in the estimated variational flow. In the new run the maximum sampled relative discrepancies for the exact variations given by shifting time, rotating the plane and scaling the solution were each below $4.4\cdot10^{-4}$. Exact agreement of sampled states between runs would not suffice to verify the frame. The billion-year proof still requires the frame, inverse, residual, orbit and join checks along the full interval.

**Between samples.** A basis fitted to the forward Taylor pilot over 100 million years gave $BC/T=19.59$ on [4,001 samples](../../applications/sjsu/native/checkpoints/basis/README.md) from a second pilot. We then restarted it inside [13 gaps of 25,000 years each](../../applications/sjsu/native/checkpoints/basis/watch/README.md). Two stored matrices at quarter-year vertices suffice to show $BC/T>25.04695$ for that set. Here the two maxima occur at different dates. The largest observed inverse was 23.5% above the original sampled maximum. No uniform rescaling brings both maxima within the tighter quadratic limits below.

Write $U_j$ for the largest inverse row sum in row $j$. For any $c>0$, rescaling column $j$ of the initial frame by $U_j/c$ sets the corresponding inverse maximum to $c$ before rounding. We used seven gaps to estimate these scales with a floor on $U_j$, then tested six other gaps. Three endpoints occur in both sets. On the combined set the product divided by $T$ fell to 21.64. This is a pilot diagnostic over 0.325% of the forward interval.

For a faster diagnostic let $\Omega$ be the constant skew form in position and relative velocity variables. Write $K=F(0)^\mathsf{T}\Omega F(0)$. For exact variational flow $F^{-1}=K^{-1}F^\mathsf{T}\Omega$. On the numerical data the maximum relative difference in the two inverse norms was below 0.075%, even though the residual in the matrix identity reached 0.01184. In three of the gaps this shortcut saved 21.2% of the pilot time including integration. Keep the rigorous residual and inverse checks in the proof.

### An integer test in both time directions

For the unaveraged planar problem [a second comparison](../../applications/sjsu/validated/SJSUFull/Giga/Result.lean) gives finite Boolean questions at 100 million and a billion years. The [arithmetic](../../applications/sjsu/validated/SJSUFull/Giga/Run.lean) uses 160 fractional bits for the state and 96 for the frame. Lean integers can grow as needed. For example, the inverse matrix proposals can exceed signed 64-bit range. The maximum degrees for position and the position rows of the frame are 80 and 48.

At duration $T$ in years use initial physical radius $10^{-4}/T^3$, frame bound 6 and inverse bound $11.1T$. The residual bounds are $3\cdot10^{-42}$ for the state and $8\cdot10^{-22}$ for its first variation. At each block end we allow an extra discrepancy of $2^{-130}$ per state coordinate and $2^{-62}$ per frame entry. The [proof](../../applications/sjsu/validated/SJSUFull/Giga/Charges.lean) charges those amounts only once every 10,000 steps. The sum of the error terms divided by the initial frame radius stays below 0.841404 at 100 million years and 0.897151 at a billion, against 0.9 allowed. [Lean checks the 0.9 bound for each horizon](../../applications/sjsu/validated/SJSUFull/Giga/Design.lean) with the standard axioms.

A local experiment with the billion-year settings checked **the first 2,500 years each way**. This used a frame chosen for a short test. Joining those two blocks gave the four-body conclusions with two compiled decisions. The two block proofs took about 379 CPU seconds apiece. The full tests would require 80,000 and 800,000 compatible blocks respectively. The small remaining margin at a billion years makes success sensitive to the inverse and residual bounds.

The 100-million-year checker also passed two joined blocks in each direction and isolated late blocks. If a candidate billion-year basis struggles with the inverse cap alone, the [reserve theorem](../../applications/sjsu/validated/SJSUFull/Reserve/Result.lean) allows $26T$ for the proposed inverse at physical radius $10^{-32}$. It retains the frame bound and residual tests.

### Can we keep a larger initial set?

A [quadratic method](../../applications/sjsu/validated/SJSUFull/Tensor/Result.lean) at one billion years targets physical radius $10^{-21}$ per component. It uses a frame bound of 2.5, an inverse bound of $10T$ with vertex test $9.99T$, a quadratic chart bound of 0.5 and a second-variation residual bound of $10^{-10}$. A [short Lean proof](../../applications/sjsu/native/tensor/block/README.md) joined 40 compiled decisions over 2,500 years each way using these settings. The backward calculation used chart values prescribed from independent affine maps.

The [staged estimates](../../applications/sjsu/validated/SJSUFull/Stages/Result.lean) let the upper radius grow from one part of the interval to the next. At one billion years the alternative uses the same physical radius with a frame bound of 3 and a chart bound of 1. In either design the chart, residuals, observations and joins need verification on the whole orbit. The larger initial set costs considerably more to check.

### Can a separate generator accelerate a Lean proof?

Yes, though the gain was modest in the first trials. Jaume suggested trying Rust or C. I implemented the Taylor recurrence in C with GMP and used its output as a suggestion. The [Lean checker](../../applications/sjsu/validated/SJSUFull/Feed/Scan.lean) reads coefficients from a file and performs all the original local tests. No C function supplies an arithmetic verdict. The [proof](../../applications/sjsu/validated/SJSUFull/Feed/Sound.lean) works for arbitrary input bytes. [Adjacent pieces](../../applications/sjsu/validated/SJSUFull/Feed/Join.lean) can use either generation method. The terminal state, matrix and time must match between proofs.

I timed both paths on the same initial and final states, with the same Lean conclusion, on four stretches of 128 quarter-year steps for each set of parameters. The entries include compilation of the proof and, in the last column, C generation. The times are CPU seconds summed over each group of four.

| Parameters | Starting years | Lean alone | C/GMP and Lean |
| --- | --- | ---: | ---: |
| 10 million | 0, 150,000, 9,882,500, 9,997,500 | 22.36 | 18.44 |
| 100 million | 0, 150,000, 85,000,000, 99,975,000 | 28.35 | 21.72 |

The savings were 17.5% and 23.4% on these short stretches. Most of the work still goes into the acceptance tests, and decoding coefficients costs time. These checks cover isolated samples. They do not prove the intervening orbit or establish the savings on a full block. Generate and discard the intermediate data on each worker to avoid transferring about 75 kB per step.

We subsequently timed [complete 2,500-year blocks](../../applications/sjsu/native/bench/README.md) in both directions. The Rust and C/GMP programs propose coefficients in separate processes. The acceptance test runs in Lean. In the first matched billion-year pair, replacing part of the C code by Rust saved about 25% of proposal time. The complete jobs with Rust and C took comparable time. [Batching several coefficients](../../applications/sjsu/native/README.md) in the Lean checker saved 20% in a later matched pair.

For the linear plan at one billion years the latter timings project to about **36,600 CPU-hours** for the 800,000 independent checks. A scenario with three rounds of checkpoint corrections gives about **48,100 CPU-hours**. Convergence on this scale remains open. See [the assumptions and the other horizons](../SJSU.md#current-cluster-estimates) before requesting an allocation. These are estimates based on a few complete blocks near the epoch.

### What about ten billion years?

Straight extrapolation of the integer settings above fails the scalar inequality. Two [rational comparisons](../../applications/sjsu/validated/SJSUFull/Long/TenBillion.lean) use the local tests of the 224/104-bit prototype and a much smaller initial physical radius of $10^{-34}$. Keeping tighter bounds on the state and variation residuals, $5.22\cdot10^{-46}$ and $7.67\cdot10^{-23}$, is critical. The uniform comparison checks proposed inverse norms up to $1.1\cdot10^{11}$. It uses the resulting true inverse bound $1.11\cdot10^{11}$ and join parameters $2^{-164}$ and $2^{-89}$. It uses at most 0.997763 of its limit.

A [second comparison](../../applications/sjsu/validated/SJSUFull/Long/HighTrace.lean) permits extra error at four million block boundaries per direction. It checks proposed inverse norms up to $10^{11}$, giving a true inverse bound of $1.01\cdot10^{11}$. The usual join parameters $2^{-224}$ and $2^{-104}$ may increase to $2^{-144}$ and $2^{-69}$ at those boundaries. The normalized sum of the charges is at most 0.854776 against a limit of 0.9. Both statements use [wider orbital bands](../../applications/sjsu/validated/SJSUFull/Rational/RationalTargets.lean). Neither estimate gives evidence that the actual trajectory will pass all the local tests. In particular we need to control the conditioning of the matrix over forty billion quarter-year steps in each direction.

The [ten-billion-year Lean test](../../applications/sjsu/validated/SJSUFull/TenGyr/Result.lean) and [checked proposal reader](../../applications/sjsu/validated/SJSUFull/Refined/Result.lean) support the longer design. The [matched trial](../../applications/sjsu/native/refined/README.md) through ±2,500 years reduced the mean per-block cost by 15.7% by proposing the high-precision gravitational coefficients separately. The horizon itself is still exploratory.

## Proposed next work

1. **Replicate the million-year computation.** Run the public generator on an independent machine and audit all 800 decisions and the final statements. Compare with the cost of replacing further blocks by kernel proofs.
2. **Replay the ten- and hundred-million-year proofs.** Audit the actual objects independently of the recorded digests. Apply the [shorter error budgets](../../applications/sjsu/precision/ShortPlan.lean) to the original checked paths and check the resulting assumption lists.
3. **Check the proposed bases on the proof trajectory.** Compare against the [numerical peaks](sjsu-full-basis-and-curvature.md#bases-fitted-with-the-checkpoint-routine), especially the forward inverse near year 983 million. Check the residuals and inverse errors along the entire trajectory. A numerical maximum alone cannot establish the required uniform bound.
4. **Keep the large-region question separate.** A wider family over a million years will need further control of the nonlinear terms or a different argument. For an averaging proof, verify divisors on the transformed action domain and include the inverse change to physical observables. A pointwise estimate of the full pulled-back bracket, with all retained terms included, is a useful early test.

The new evidence changes the cost of following a specified orbit. Control of a large region of initial conditions for a million years remains open.
