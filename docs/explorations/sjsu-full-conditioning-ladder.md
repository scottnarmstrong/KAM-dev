# Does one frame last a billion years? Conditioning of the planar SJSU orbit by decades

Research note, 20 December 2026. Project baseline `1b847f93e`. This note follows item 3 of the proposed work in [the moving-frame note](sjsu-full-validated-integration.md): test the conditioning of one transported frame over successive decades of time. The programs and result files are in [applications/sjsu/conditioning](../../applications/sjsu/conditioning/README.md).

**Everything here is binary64 arithmetic with a symplectic splitting method.** It is an independent implementation and shares no code with the external trajectory checker. This note changes no theorem, frozen statement or trust policy, and it proves nothing.

## The question

The conditional theorems `PlanarBridge.fullTenMillion` and `PlanarBridge.fullBillion` of the [validated application](../../applications/sjsu/validated/README.md) assume uniform caps at every quarter-year vertex. In [`UniformTests`](../../applications/sjsu/validated/SJSUFull/Rational/RationalUniform.lean) the transported frame has norm at most 6. Its approximate inverse has norm at most $1.1\cdot10^8$ for ten million years and $1.1\cdot10^{10}$ for a billion. The scale of the frame is free, so the caps say

$$
B\,C\le 66\,T ,\qquad T\text{ in years.}
$$

The moving-frame note measured $BC/T$ of 29 forward and 33 backward at a million years from its traces. For a billion years it has a sparse floating pilot with about 32 and a growing error in the invariant skew form. The same theorems require every vertex reading of the osculating elements to lie in fixed [windows](../../applications/sjsu/validated/SJSUFull/Rational/RationalTargets.lean).

Three questions follow. Does a single frame meet the cap at each decade up to $10^9$ years? Do the elements stay in the windows? How good must the pilot be that selects the frame?

## Summary

1. **The validated numbers reproduce.** An independent integrator gives the three eccentricities quoted in the moving-frame note to all seven printed digits and puts the norm of the flow derivative at $+10^6$ years inside its validated interval.
2. **The cap is met at every decade through $10^9$ years in both directions, with a factor of at least 2 to spare.** With one fitted frame per horizon, the maximum of $BC/T$ over every step is 12 to 21 up to $10^6$ years, 25 to 29 at $10^7$ and $10^8$ years, and 29 to 32 at $10^9$ years: 31.9 forward at a one-year step, 29.0 forward at a half-year step and 30.0 backward. No frame can do better than 17.2 at $10^8$ years or 17.3 to 17.5 at $10^9$. The norm of the flow derivative grows linearly through $10^9$ years in both directions.
3. **The Table 1 orbit librates in a three-body mean-motion resonance.** The angle $3\lambda_J-5\lambda_S-7\lambda_U+2\varpi_5+7\varpi_6$ oscillates about zero with amplitude 1.01 rad and period 19.4 million years. These are limits for zero step. At a one-year step they are 1.06 rad and 19.5 million years, and the amplitude is then the same to three digits in each of ten consecutive windows of 100 million years. The mean axes of the three planets follow a pendulum model to a few percent. This is regular motion. It doubles the growth rate of the flow derivative between 4 and 15 million years, so conditioning measured over a million years does not extrapolate.
4. **A frame is only as good as the flow that selected it.** A frame fitted with a one-year step and transported with a half-year step loses a factor 1.5 in $BC$ at $10^8$ years. A frame fitted with a half-year step and transported with a quarter-year step loses 1.5%. The loss grows with the horizon. At $10^9$ years the one-year frame gives $BC/T=809$ on the half-year flow, twelve times the cap. The half-year frame gives 44 on the quarter-year flow, a factor 1.5 below the cap where its own flow left 2.3. Rounding is not the cause. **A one-year step is too coarse to select the frame for a billion-year validated run, and a half-year step passes with little to spare.**
5. **The elements stay inside the windows for $10^9$ years in both directions**, at every step of a one-year-step orbit.

## Method

The initial point is the planar centre of [Table.lean](../../applications/sjsu/validated/SJSUFull/Analysis/Table.lean). The integrator works in canonical heliocentric variables $(q_i,w_i)$, with $w_i$ the Kepler velocity, and splits the Hamiltonian into the three Kepler problems with $\mu_i=\kappa(1+c_i)$ and the planetary interaction. It is $\mathrm{SABA}_4$ of Laskar and Robutel. Each factor is an exact flow. The derivative of each factor is computed with the same formulas, so the tangent map is the exact derivative of the numerical map up to rounding, and it is symplectic.

A frame is a matrix $F(0)$ in the physical coordinates $(q,v)$ and $F(t)=D\varphi_t\,F(0)$. The program also transports $\Omega^{-\mathsf T}F(0)^{-\mathsf T}$, where $\Omega$ is the symplectic form. This gives $F(t)^{-1}$ without inverting a matrix during the run. Every column is transported on its own scale, which matters because the columns differ in size by a factor of order $T$. Norms are maximum absolute row sums. $B$ and $C$ are the largest norms of $F(t)$ and $F(t)^{-1}$.

For each horizon the ladder does the following.

1. A pass with the frame of the previous horizon stores 20,000 samples of $F$ and $F^{-1}$.
2. The frame is refitted to the samples by the recipe of the moving-frame note: singular vectors of the stacked samples, then scale each column so that the rows of the inverse have equal maxima. For fixed column directions this scaling is optimal. A coordinate search over elementary column operations then lowers the sampled product further.
3. **A second pass with the fitted frame records $B$ and $C$ over every step.** These are the reported values.

The local truncation error of the splitting is of relative order $\varepsilon^2(hn)^2$ in the Hamiltonian, where $\varepsilon\approx10^{-3}$ is the mass ratio, $h$ the step and $n$ Jupiter's mean motion. The maximum relative energy error up to $10^8$ years is $1.8\cdot10^{-9}$, $4.4\cdot10^{-10}$ and $1.3\cdot10^{-10}$ for steps of 1, ½ and ¼ year. Over $10^9$ years it reaches $1.9\cdot10^{-9}$ and $5.9\cdot10^{-10}$ for steps of 1 and ½ year, so rounding adds a drift of order $10^{-10}$.

## Agreement with the validated values

The moving-frame note quotes three eccentricities from its validated planar run. The second column is the Richardson limit in $h^2$ of the present integrator from steps of ½ and ¼ year.

| Quantity | This pilot | Validated interval |
|---|---:|---|
| $e_J$ at $+577072$ years | 0.025992038 | [0.0259920, 0.0259921] |
| $e_S$ at $-17500$ years | 0.085343720 | [0.0853437, 0.0853438] |
| $e_U$ at $-500000$ years | 0.003940301 | [0.0039403, 0.0039404] |
| $\lVert D\varphi_T\rVert$ at $T=+10^6$ years | $4.982\cdot10^6$ | $[4.961,5.003]\cdot10^6$ |

At a one-year step the eccentricities differ from these limits in the sixth digit. The tangent of the map was checked against central differences of the map to $8\cdot10^{-9}$, and the map against an explicit Runge–Kutta solution of the Sun-relative equations.

## One frame per horizon

The values are maxima over every step of the second pass. The cap in the last column is $66$.

| Years | Direction | Step (yr) | $B$ | $C$ | $BC/T$ | $C$ when $B=6$ | Cap on $C$ |
|---|---|---:|---:|---:|---:|---:|---:|
| $10^3$ | forward | ½ | 1.000 | $1.241\cdot10^{4}$ | 12.4 | $2.07\cdot10^{3}$ | |
| $10^4$ | forward | ½ | 1.107 | $1.137\cdot10^{5}$ | 12.6 | $2.10\cdot10^{4}$ | |
| $10^5$ | forward | ½ | 1.029 | $1.405\cdot10^{6}$ | 14.5 | $2.41\cdot10^{5}$ | |
| $10^6$ | forward | ½ | 1.088 | $1.387\cdot10^{7}$ | 15.1 | $2.52\cdot10^{6}$ | |
| $10^6$ | backward | ½ | 1.256 | $1.580\cdot10^{7}$ | 19.8 | $3.31\cdot10^{6}$ | |
| $10^7$ | forward | 1 | 1.209 | $2.417\cdot10^{8}$ | 29.2 | $4.87\cdot10^{7}$ | $1.1\cdot10^{8}$ |
| $10^7$ | forward | ½ | 1.159 | $2.411\cdot10^{8}$ | 27.9 | $4.66\cdot10^{7}$ | $1.1\cdot10^{8}$ |
| $10^7$ | forward | ¼ | 1.125 | $2.302\cdot10^{8}$ | 25.9 | $4.32\cdot10^{7}$ | $1.1\cdot10^{8}$ |
| $10^7$ | backward | ½ | 1.088 | $2.269\cdot10^{8}$ | 24.7 | $4.12\cdot10^{7}$ | |
| $10^8$ | forward | 1 | 1.076 | $2.420\cdot10^{9}$ | 26.0 | $4.34\cdot10^{8}$ | |
| $10^8$ | forward | ½ | 1.078 | $2.630\cdot10^{9}$ | 28.4 | $4.73\cdot10^{8}$ | |
| $10^8$ | forward | ¼ | 1.091 | $2.492\cdot10^{9}$ | 27.2 | $4.53\cdot10^{8}$ | |
| $10^8$ | backward | ½ | 1.145 | $2.284\cdot10^{9}$ | 26.1 | $4.36\cdot10^{8}$ | |
| $10^8$ | backward | 1 | 1.085 | $2.488\cdot10^{9}$ | 27.0 | $4.50\cdot10^{8}$ | |
| $10^9$ | forward | 1 | 1.171 | $2.726\cdot10^{10}$ | 31.9 | $5.32\cdot10^{9}$ | $1.1\cdot10^{10}$ |
| $10^9$ | forward | ½ | 1.213 | $2.391\cdot10^{10}$ | 29.0 | $4.83\cdot10^{9}$ | $1.1\cdot10^{10}$ |
| $10^9$ | backward | 1 | 1.291 | $2.325\cdot10^{10}$ | 30.0 | $5.00\cdot10^{9}$ | |

The full table for all steps is in [tables.md](../../applications/sjsu/conditioning/results/tables.md). The three step sizes agree at each horizon. The frames differ, because the fit is a local search.

At $10^9$ years the frame is largest near both ends of the run. Over successive spans of $10^8$ years the norm of the inverse is at most $2.44\cdot10^{10}$ in the first, $1.98\cdot10^{10}$ in the fourth and $2.73\cdot10^{10}$ in the last. The norm of the frame follows the same pattern: 1.11, 0.96 and 1.17. A frame balanced against linear shear behaves this way.

**A lower bound.** For any frame, $BC\ge\lVert F(t)F(s)^{-1}\rVert=\lVert D\varphi_t(D\varphi_s)^{-1}\rVert$ for every pair of times. Take all pairs of 20,001 equally spaced times of the run.

| Years | Step (yr) | Largest norm | Attained at | Lower bound for $BC/T$ | Fitted |
|---|---:|---:|---|---:|---:|
| $10^8$ | 1 | $1.717\cdot10^{9}$ | $t=2.07\cdot10^6$, $s=9.756\cdot10^7$ | 17.2 | 26.0 |
| $10^9$ | 1 | $1.741\cdot10^{10}$ | $t=9.984\cdot10^8$, $s=4.55\cdot10^6$ | 17.4 | 31.9 |
| $10^9$ | ½ | $1.755\cdot10^{10}$ | $t=9.951\cdot10^8$, $s=4.55\cdot10^6$ | 17.5 | 29.0 |
| $10^9$, backward | 1 | $1.729\cdot10^{10}$ | $t=-9.932\cdot10^8$, $s=-5.455\cdot10^7$ | 17.3 | 30.0 |

So the fitted frames are within a factor 1.5 to 1.8 of the best possible, and the best possible constant does not grow from $10^8$ to $10^9$ years.

**What the margin buys.** In the uniform comparison of the moving-frame note the quadratic term is

$$
N\,\frac{h(1+h)^2}{(1-h^2)^3}\,(BC)^2\rho ,\qquad N=4T,\ h=\tfrac14 .
$$

Take $B=6$, the bound $1.2\cdot10^{10}$ that the Lean test derives for the inverse from its cap, and $\rho=10^{-31}$. The term is then 0.98 for a billion years. With the measured $BC=3.19\cdot10^{10}$ it is 0.19. This term alone would admit a radius near $4.7\cdot10^{-31}$ at the acceptance threshold 0.9, or leave more room for the defect terms at the designed radius.

## The growth rate changes between 4 and 15 million years

The norm of the flow derivative depends on no frame. Its ratio to $t$ on the Table 1 orbit, forward, one-year step, 20,000 samples:

| Years | min | median | max |
|---|---:|---:|---:|
| $10^5$ to $10^6$ | 3.95 | 4.97 | 6.56 |
| $10^6$ to $4\cdot10^6$ | 4.30 | 5.6 | 7.32 |
| $4\cdot10^6$ to $6\cdot10^6$ | 4.57 | 6.48 | 8.50 |
| $6\cdot10^6$ to $8\cdot10^6$ | 6.03 | 8.75 | 11.09 |
| $8\cdot10^6$ to $10^7$ | 7.56 | 10.71 | 13.07 |
| $10^7$ to $2\cdot10^7$ | 8.80 | 12.5 | 15.04 |
| $2\cdot10^7$ to $4\cdot10^7$ | 8.20 | 11.6 | 13.97 |
| $4\cdot10^7$ to $10^8$ | 8.33 | 11.69 | 14.02 |
| $10^8$ to $2\cdot10^8$ | 8.34 | 11.67 | 14.03 |
| $2\cdot10^8$ to $4\cdot10^8$ | 8.24 | 11.64 | 14.12 |
| $4\cdot10^8$ to $6\cdot10^8$ | 8.17 | 11.62 | 14.13 |
| $6\cdot10^8$ to $8\cdot10^8$ | 8.27 | 11.64 | 14.04 |
| $8\cdot10^8$ to $10^9$ | 8.23 | 11.65 | 14.19 |

The rows up to $10^8$ years come from a run of that length with 20,000 samples, the later rows from the billion-year pass. The growth is linear before 4 million years and linear after 20 million, with a rate 2.2 times larger. From $2\cdot10^7$ to $10^9$ years the median stays between 11.6 and 11.7 in every window, and a power-law fit over the last decade has exponent 1.0000. Backward the medians are 11.5 to 11.7 over the same range and the exponent is 1.002. Forward at a half-year step they are 11.7 and the exponent is 1.002. **There is no sign of exponential growth in a billion years in either direction.** A million-year run sees only the first regime. The validated million-year figures therefore say little about the constant at ten million years or beyond.

## The orbit librates in a three-body resonance

The combination $3n_J-5n_S-7n_U$ of the mean motions is $-1.0012\cdot10^{-3}$ rad/yr. This is the divisor that the [research plan, §2.5](sjsu-full-research-plan.md) lists for the harmonic $(3,-5,-7)$. The secular frequencies of the three leading eccentricity modes are $g_5=2.035\cdot10^{-5}$, $g_6=1.3717\cdot10^{-4}$ and $g_7=1.153\cdot10^{-5}$ rad/yr. Then $2g_5+7g_6=1.0009\cdot10^{-3}$. The sum of the two is $-2.8\cdot10^{-7}$ rad/yr, which is within the libration rate of $\pm3.5\cdot10^{-7}$ rad/yr found below.

Let $\varpi_5$ be the phase of the $g_5$ term in Jupiter's eccentricity vector and $\varpi_6$ the phase of the $g_6$ term in Saturn's, from a linear fit of the three eccentricity vectors to the three modes. Define

$$
\sigma=3\lambda_J-5\lambda_S-7\lambda_U+2\varpi_5+7\varpi_6 .
$$

Along the forward orbit at a one-year step, with a running mean over a million years:

| Quantity | Value over $10^9$ years |
|---|---|
| Centre of $\sigma$ | 0.001 rad |
| Range of $\sigma$ about the centre | $[-1.061,+1.058]$ rad |
| Range in each of ten windows of $10^8$ years | $[-1.061,-1.059]$ to $[+1.057,+1.058]$ rad |
| Libration period, mean of 50 cycles | 19.52 million years |
| Single cycles | 19.32 to 19.78 million years |

**The Table 1 orbit lies inside this resonance and librates.** It is the planar counterpart of the Jupiter–Saturn–Uranus resonances of Murray and Holman. The amplitude is steady over fifty periods, so there is no sign of a chaotic layer. The neighbouring arguments, with $(\varpi_5,\varpi_6,\varpi_7)$ multiplicities $(1,7,1)$ and $(3,7,-1)$, circulate with periods near 0.7 million years, far from the libration frequency.

**A pendulum check.** In a resonance with $k=(3,-5,-7)$ the actions $L_i=\frac{c_i}{1+c_i}\sqrt{\mu_ia_i}$ move along $k$. With Kepler's law this fixes how the mean axis of each planet follows the rate of $\sigma$:

$$
\delta a_i=s_i\,\delta\dot\sigma ,\qquad s_i=\frac{2a_ik_i}{L_iD},\qquad D=-3\sum_j\frac{k_j^2n_j}{L_j}.
$$

The measured $s_i$ is the ratio of the Fourier amplitudes of the running-mean axis and of $\dot\sigma$ at the libration frequency, over the billion years.

| Planet | Measured $s_i$ (AU yr/rad) | Pendulum model | Part out of phase |
|---|---:|---:|---:|
| Jupiter | $-0.1744$ | $-0.1750$ | 0.0001 |
| Saturn | 1.3389 | 1.3201 | $-0.0007$ |
| Uranus | 16.49 | 17.16 | $-0.0004$ |

The three axes oscillate in phase with $\dot\sigma$ and in the predicted proportions. A pendulum with amplitude 1.06 rad and period 19.52 million years has a small-amplitude period of 18.2 million years. On this orbit the mean axis of Uranus then moves by $\pm6.0\cdot10^{-6}$ AU, and the separatrix is at $\pm1.2\cdot10^{-5}$ AU.

**Dependence on the step.** The same analysis over the first $10^8$ years, for three steps:

| Step (yr) | Amplitude of $\sigma$ (rad) | Libration period (Myr) | Small-amplitude period (Myr) | $s_U$ (AU yr/rad) |
|---:|---:|---:|---:|---:|
| 1 | 1.0594 | 19.520 | 18.158 | 16.487 |
| ½ | 1.0229 | 19.435 | 18.170 | 16.486 |
| ¼ | 1.0144 | 19.416 | 18.173 | 16.487 |
| limit in $h^2$ | 1.012 | 19.41 | | |

The differences fall by a factor 4.3 when the step is halved. The pendulum is the same for the three maps. What changes is where the initial point sits inside it. The one-year map puts it 5% further from the centre of the resonance than the limit does. The secular frequencies agree to five digits.

**A control.** Raise the tabulated axis of Uranus by $10^{-4}$ AU. The critical angle then circulates, with a period of 1.6 million years. The ratio $\lVert D\varphi_t\rVert/t$ of the control orbit has median between 5.2 and 5.8 in every window up to $10^8$ years, with no change of regime. The libration is what doubles the growth rate. The fitted product of the control orbit is 20 at $10^7$ years and 27 at $10^8$, so the frame product itself also rises for other reasons as the horizon grows.

Three consequences.

- For the moving-frame method the resonance is harmless. The method needs no divisor. It only needs the tangent growth to stay linear, and it does.
- For any averaging route the harmonic $(3,-5,-7)$ with $2\varpi_J+7\varpi_S$ cannot be removed at this initial datum. It has to be kept as a pendulum. The plan's divisor of $-1.00\cdot10^{-3}$ is the mean-longitude part only.
- A statement about a neighbourhood of this orbit over many libration periods has to live with a separatrix. In the mean axis of Uranus it is $1.2\cdot10^{-5}$ AU from the centre of the resonance, twice the excursion of this orbit. The control orbit, $10^{-4}$ AU away, is outside.

## A frame is only as good as the flow that selected it

Take the frame fitted with one step size and transport it with another. The table gives the per-step maxima of that pass next to those of the frame's own flow.

| Years | Frame from step | Flow with step | $B$, own flow | $B$ | $C$ ratio | $BC/T$, own flow | $BC/T$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $10^6$ | 1 | ¼ | 1.071 | 1.074 | 1.001 | 16.7 | 16.8 |
| $10^7$ | 1 | ¼ | 1.209 | 1.212 | 1.053 | 29.2 | 30.9 |
| $10^7$ | 1 | ½ | 1.209 | 1.212 | 1.043 | 29.2 | 30.6 |
| $10^7$ | ½ | ¼ | 1.159 | 1.155 | 1.002 | 27.9 | 27.9 |
| $10^8$ | 1 | ½ | 1.076 | 1.347 | 1.195 | 26.0 | 39.0 |
| $10^8$ | ½ | ¼ | 1.078 | 1.102 | 0.993 | 28.4 | 28.8 |
| $10^9$ | 1 | ½ | 1.171 | 6.388 | 4.645 | 31.9 | 808.8 |
| $10^9$ | ½ | ¼ | 1.213 | 1.819 | 1.012 | 29.0 | 44.0 |

A likely reading is this. The frame fitted at a one-year step is adapted to the invariant torus of the one-year map. The half-year map has a slightly different torus through the same point. The libration amplitudes above measure the difference: 1.059 rad for the one-year map and 1.023 rad for the half-year map. The mismatch is sheared at the rate of the flow derivative, so the loss grows with the horizon. Halving both steps reduces the excess of $BC$ at $10^8$ years from 50% to 1.5%, and the excess of $B$ from 0.27 to 0.024. **At $10^9$ years the one-year frame fails on the half-year flow.** Its norm rises almost linearly in time, from 1.1 in the first $10^8$ years to 6.4 in the last, and the norm of its inverse from $3.3\cdot10^{10}$ to $1.27\cdot10^{11}$. The product is 809 per year against a cap of 66. On its own flow the same frame gives 31.9.

The half-year frame passes on the quarter-year flow at $10^9$ years, with less margin than on its own flow. Its norm stays below 1.2 for the first $4\cdot10^8$ years and then rises steadily to 1.82. On its own flow the maximum is 1.21. The norm of its inverse changes by 1.2%. The product is 44.0 per year, which leaves a factor 1.5 below the cap where the frame's own flow left 2.3. Halving both steps reduces the excess of $B$ at $10^9$ years from 5.2 to 0.61. In the quadratic term of the comparison above, a product of 44 per year gives 0.37 at the radius $10^{-31}$, against 0.16 for the half-year frame on its own flow.

Rounding does not explain the loss. Rebuilding the program without fused multiply-add changes the final position at $10^8$ years by $10^{-3}$ AU. The norms of the same frame are unchanged to four digits.

For the billion-year validated run this is the main practical point. The frame is chosen before the run and the run pays for a poor choice only at the end. The pilot that selects it must follow the tangent flow of the exact equations more closely than a one-year step does. With this integrator a half-year step is enough for $10^8$ years. For $10^9$ years it passes the test against the quarter-year flow with a factor 1.5 to spare, and its norm is still rising at the end. The quarter-year flow is not the exact flow either. By the step dependence of the libration amplitude, the exact flow is about 30% further from the half-year map than the quarter-year map is. A quarter-year step, or a method of higher accuracy in the planetary interaction, is the safer choice for $10^9$ years. No frame was fitted with a quarter-year step at $10^9$ years here. The moving-frame note reports a one-year-step fourth-order splitting pilot at $10^9$ years. The frame of such a pilot should not be used for the validated run without this test. The quadratic method added to that note on 21 December also takes its initial curvature from a pilot history, so the same question arises there. It was not tested here. Refitting the frame at each decade from the validated frames themselves would avoid the issue. Whether the recurrence allows a change of frame between decades without losing the coefficient one is a question for the Lean development.

## Elements and distances over a billion years

Extremes over every step of a forward orbit with a one-year step, $10^9$ years. The windows are those of `Long.windows`. The backward orbit gives the same intervals to the digits shown, with a minimum distance of 7.675 AU between Saturn and Uranus.

| Planet | Physical axis (AU) | Window | Eccentricity | Ceiling |
|---|---|---|---|---:|
| Jupiter | [5.2011, 5.2047] | [5.181, 5.229] | [0.0260, 0.0619] | 0.066 |
| Saturn | [9.5125, 9.5922] | [9.451, 9.649] | [0.0073, 0.0899] | 0.094 |
| Uranus | [19.1034, 19.3244] | [19.001, 19.429] | [0.0024, 0.0670] | 0.074 |

The minimum distance to the Sun is 4.8807 AU. The minimum mutual distances are 3.678 AU for Jupiter and Saturn, 12.580 AU for Jupiter and Uranus and 7.673 AU for Saturn and Uranus. Two runs give these digits: the orbit without a frame and the billion-year pass of the ladder. Their rounding differs, and after a billion years the two orbits are apart by a small phase. The maxima of the eccentricities are reached within the first ten million years and do not move afterwards. These agree with the billion-year figures of the [research plan, §2.10](sjsu-full-research-plan.md), which came from a different integrator.

## Limits of these experiments

- **Arithmetic.** Binary64 throughout. The defect of $F^{-1}F-I$ grows to $1.2\cdot10^{-4}$ at $10^8$ years and $1.3\cdot10^{-2}$ at $10^9$. Each of $F$ and $F^{-1}$ is transported column by column and keeps its relative accuracy, but a billion years is the last decade this arithmetic can reach.
- **The flow.** The pilot follows the exact orbit of a map that differs from the Newtonian flow at relative order $10^{-9}$ in the Hamiltonian. The frames are fitted to that map. The previous section shows that this matters for reuse.
- **The fit.** The search is local and its result depends on the step size and the previous frame. The reported products are upper bounds for the best frame, and the lower bound above brackets it within a factor 1.8.
- **Vertices.** The maxima are over the steps of the pilot, one per year for the long runs. The Lean caps concern quarter-year vertices.
- **Scope.** Planar Table 1 orbit only. The spatial example was not run. At $10^9$ years the forward ladder was run at steps of 1 and ½ year and the backward ladder at a one-year step.

## Proposed next work

1. **A high-accuracy pilot for the billion-year frame.** Use an integrator whose tangent flow matches the exact one to about $10^{-11}$ over the run, in extended precision. Check the selected frame by transporting it with a second, independent method at $10^8$ and $10^9$ years before any validated run starts.
2. **Decide whether frames may change between decades.** If the Lean recurrence can absorb a change of frame at a few vertices, the frame can be refitted from validated data and the pilot matters less.
3. **Use the libration.** The 19.4-million-year libration is a sharp, independent test for any long validated trace: the angle $\sigma$ and the mean axes of the three planets must reproduce it.
4. **The spatial example.** Repeat the ladder for the spatial example, where the node longitudes enlarge the resonant multiplet.
