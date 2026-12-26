# A basis for a billion years, and one quadratic chart for a whole run

Research note, 21 December 2026. Project baseline `c5d613edf`. It continues [the conditioning note](sjsu-full-conditioning-ladder.md) and addresses two open points of [SJSU HQ](../SJSU.md). For a billion years the outlook asks for an adequate basis. For the [quadratic designs](../../applications/sjsu/native/quadratic/README.md), the [driver's page](../../applications/sjsu/native/tensor/README.md) says that no estimate guarantees that a single initial chart will fit an entire long trajectory. The programs and result files are in [applications/sjsu/conditioning](../../applications/sjsu/conditioning/README.md).

**Everything here is binary64 arithmetic with a symplectic splitting method, except the correction passes and the Lean proofs.** The fits use [balance.py](../../applications/sjsu/native/checkpoints/balance.py) of the checkpoint tools. The comparisons read the output of their [pilot](../../applications/sjsu/native/checkpoints/pilot.cpp), the calculators of the [tight](../../applications/sjsu/native/quadratic/budget.py) and [staged](../../applications/sjsu/native/quadratic/stages.py) quadratic designs, the [test of a supplied basis](../../applications/sjsu/native/checkpoints/basis/README.md) with its [gap monitor](../../applications/sjsu/native/checkpoints/basis/watch/README.md), and the stored 32-year example of the [quadratic driver](../../applications/sjsu/native/tensor/README.md). This note changes no theorem, frozen statement or trust policy, and it proves nothing.

## Summary

1. **A proposed basis for each direction at $10^9$ years.** Fitted with `balance.fit` on the whole run. At every half-year step of the whole run the frame row sum is at most 3.30 in both directions. The exact inverse is at most $7.05\cdot10^9$ forward and $6.71\cdot10^9$ backward. So $BC/T$ is **23.2 forward and 22.2 backward**. The Lean plan allows 6, $1.1\cdot10^{10}$ and 66. A quarter-year step over the whole run gives the same two products to 0.05%. **The Taylor pilot of the checkpoint tools, run from both bases for the whole $10^9$ years, gives 23.3 and 22.2.** Its frame norm is the same to 9 parts per million forward and 0.6 backward. Its frame, inverted directly at every quarter-year vertex of the whole run, has an inverse of at most $7.07\cdot10^9$ and $6.71\cdot10^9$. Late in the run neither program fixes the inverse to better than about 1%.
2. **The proposal does not depend on the flow once the flow is accurate.** At $10^8$ years a basis fitted with a half-year step gives the same $B$ and $C$ to four digits at a quarter-year step. The Taylor pilot of the checkpoint tools, run from the same basis, gives the same largest frame row sum over all its quarter-year ticks: 2.3994 forward and 2.4216 backward, against 2.3994 and 2.4224 here.
3. **One initial chart serves a whole run.** With a single fitted tensor per horizon, the curvature norm $H$ at every step is 0.15 over $10^6$ years, 0.28 forward and 0.47 backward over $10^7$, and 0.28 and 0.32 over $10^8$. In the scale-free form $H/B^2$ it does not grow with the horizon. **Over $10^9$ years it is 0.62 forward and 0.55 backward at every step.** With the adjusted column lengths of item 8 it is 0.63 and 0.53.
4. **The measured norms fit the quadratic designs.** The tight designs `10` and `100` cap the frame at 2.5, the proposed inverse at $9.99\,T$ and the curvature at 0.5. The bases and charts for $10^7$ and $10^8$ years meet all three as they stand, in both directions. So they also meet the staged designs, whose caps are 3 and 1. At $10^9$ years the frame exceeds both frame caps. A scalar factor between 0.71 and 0.91 brings frame and inverse under the caps of `1000staged` in both directions, which then allow a curvature between 1.2 and 2.0 in the unscaled frame. For `1000` the factor is 0.71 to 0.76 and the curvature allowed 0.87 to 1.0. The billion-year values of item 3 lie below both limits, and below the 1.35 that the scale chosen by SJSU HQ allows.
5. **Starting points in the format of the quadratic driver.** The frames and charts are exported as `.pin` files. The exporter reproduces the recorded hashes of the driver's 32-year example. The second-variation program reproduces the saved curvature of that example, 19.975320108 forward, to 13 digits.
6. **On the gap monitor of SJSU HQ the $10^8$ basis gives 20.6.** The [monitor](../../applications/sjsu/native/checkpoints/basis/watch/README.md) restarts the forward Taylor pilot inside 13 gaps at difficult dates and inspects every quarter-year vertex. The basis stored there gives $BC/T=25.05$, above the 24.975 that the tight designs allow for a common scale. Adjusted by column lengths it gives 21.64. The forward basis of this note, unchanged, gives **20.60**, and **19.17** after the adjustment of item 8. In every gap the monitor and the symplectic flow agree on $B$ and $C$ to $5\cdot10^{-4}$.
7. **The bases as matrices for `axes.py`.** The files `results/axes_*.txt` have the format of the [supplied-basis test](../../applications/sjsu/native/checkpoints/basis/README.md). SJSU HQ [applied the billion-year bases](../../applications/sjsu/native/checkpoints/basis/billion/README.md) to its saved Taylor calculations and restarted its pilot near the peaks found here. The forward and backward frame peaks and the backward inverse peak agree with the quarter-year values of this note to within 10 parts per million. **Lean then checked the first 2,500 years in each direction from the two bases.**
8. **Column lengths adjusted on every-step maxima lower the product further.** Rescaling the columns so that every row of the inverse has the same largest row sum over every step brings $BC/T$ at $10^8$ years from 21.9 and 22.3 to **20.5 in both directions**, confirmed at every step. At $10^9$ years it brings the product from 23.2 and 22.2 to **21.5 forward and 21.6 backward**, at every half-year step of the whole run, and to 21.6 in both directions at a quarter-year step. On the Taylor pilot the adjusted bases give 21.59 and 21.71. The curvature of the adjusted bases is 0.63 and 0.53 at every step, and the largest radius of design `1000` rises by 11% forward and 5% backward.
9. **The largest radius of a design follows $B$ and $C$, and hardly $H$.** In the scalar test of the tight designs it falls roughly as $B^{1.3}C^{1.6}$, and halving $H$ raises it by 7%. A fit of the column directions on the billion-year samples lowers $H$ by 15% to 24% on samples held out of the fit and leaves $BC$ within 2% there. So it would enlarge the radius by 2% to 5%, and the bases stand as fitted.
10. **Lean has proved confinement of the full planar system for $10^8$ years in each direction**, after $10^7$ years two days before. The proof starts from tables built with the adjusted column lengths of item 8. Its 80,000 blocks rely on compiled evaluation, as in the million-year certificate, and it has not been rerun independently. See [the proof jobs](#the-proof-jobs-on-whole-nodes).
11. **Tables for the whole $10^9$ years now satisfy every join test.** After five [correction passes](#correction-passes-over-the-whole-run) the start states of 400,000 blocks per direction join within 7.5% of the tolerance of the design `1000`. This is not a proof for $10^9$ years. The Lean check of the 800,000 blocks began on 25 December. The first tenth is complete and gives item 10.

## A more accurate symplectic pilot

The conditioning note found that a frame fitted with $\mathrm{SABA}_4$ at a one-year step fails on the half-year flow at $10^9$ years. The cause is the term of order $\varepsilon^2h^2$ in the error of that scheme. The pilot now also offers $\mathrm{ABA}(8,6,4)$ of Blanes, Casas, Farrés, Laskar, Makazaga and Murua, whose error is of order $\varepsilon h^8+\varepsilon^2h^6+\varepsilon^3h^4$. The planetary interaction is still advanced by the symmetric product of its momentum and position parts, which leaves a term of order $\varepsilon^3h^2$. The coefficients were checked against the quadrature conditions of order 8 in 50-digit arithmetic.

The [Taylor pilot](../../applications/sjsu/native/checkpoints/pilot.cpp) of the checkpoint tools integrates the same equations at quarter-year steps with the low orders of the state in 96-bit fixed point. Over a few thousand years it is exact for this purpose. The table gives the largest difference from it in the twelve physical coordinates, and the relative difference of the flow derivative.

| Scheme | Step (years) | State, 1,000 years | State, 2,000 years | Derivative, 2,000 years |
|---|---:|---:|---:|---:|
| $\mathrm{SABA}_4$ | 1 | $6.6\cdot10^{-6}$ | $1.5\cdot10^{-5}$ | $2.1\cdot10^{-6}$ |
| $\mathrm{SABA}_4$ | ½ | $1.6\cdot10^{-6}$ | $3.6\cdot10^{-6}$ | $5.3\cdot10^{-7}$ |
| $\mathrm{SABA}_4$ | ¼ | $4.0\cdot10^{-7}$ | $9.0\cdot10^{-7}$ | $1.3\cdot10^{-7}$ |
| $\mathrm{ABA}(8,6,4)$ | 1 | $1.4\cdot10^{-7}$ | $2.7\cdot10^{-7}$ | $2.0\cdot10^{-8}$ |
| $\mathrm{ABA}(8,6,4)$ | ½ | $2.5\cdot10^{-9}$ | $5.4\cdot10^{-9}$ | $5.7\cdot10^{-10}$ |
| $\mathrm{ABA}(8,6,4)$ | ¼ | $5.4\cdot10^{-10}$ | $1.1\cdot10^{-9}$ | $1.2\cdot10^{-10}$ |

At a half-year step the new scheme is 600 times closer to the Taylor pilot than the old one. Below a half-year step its error falls like $h^2$, as the term $\varepsilon^3h^2$ predicts. **The agreement also confirms that the two programs integrate the same equations in the same coordinates.**

One pass over $10^9$ years with a frame and its inverse takes about 2.5 hours at a half-year step on one Apple M5 performance core. The Taylor pilot ran at 62 microseconds per year on the same core, about 17 hours for $10^9$ years in one direction. It carries the state far more accurately, which the checkpoint proposals need. For choosing a basis the symplectic pilot has two advantages. Its tangent map is the exact derivative of a symplectic map, and it transports the exact inverse of the frame.

## Bases fitted with the checkpoint routine

For each horizon and direction [basis.py](../../applications/sjsu/conditioning/basis.py) does three things.

1. It transports a seed frame with $\mathrm{ABA}(8,6,4)$ at a half-year step and stores 20,001 samples.
2. It calls `balance.fit`, the routine behind `coarse.py`, with twelve cycles. The fit holds the sampled inverse at a chosen multiple of $T$ and lowers the sampled frame norm. The multiple is 8 up to $10^8$ years and 6 at $10^9$. The result is rounded to multiples of $2^{-60}$.
3. It transports the rounded frame and its exact inverse and records the largest row sums **at every step**.

The Lean plans [`Giga.hundred` and `Giga.billion`](../../applications/sjsu/validated/SJSUFull/Giga/Plans.lean) require a frame row sum of at most 6 and a proposed inverse row sum of at most $11\,T$ at every vertex, so a product of at most 66.

| Years | Direction | Sampled $B$ | Sampled $BC/T$ | $B$ every step | $C/T$ every step | $BC/T$ every step | Defect of $F^{-1}F-I$ |
|---|---|---:|---:|---:|---:|---:|---:|
| $10^{6}$ | forward | 1.304 | 10.43 | 1.304 | 8.284 | **10.80** | $3.3\cdot10^{-7}$ |
| $10^{6}$ | backward | 1.239 | 9.92 | 1.269 | 8.214 | **10.42** | $3.0\cdot10^{-7}$ |
| $10^{7}$ | forward | 2.065 | 16.52 | 2.093 | 8.628 | **18.06** | $7.4\cdot10^{-6}$ |
| $10^{7}$ | backward | 2.158 | 17.26 | 2.170 | 8.532 | **18.52** | $1.3\cdot10^{-5}$ |
| $10^{8}$ | forward | 2.370 | 18.96 | 2.399 | 9.131 | **21.91** | $2.4\cdot10^{-4}$ |
| $10^{8}$ | backward | 2.384 | 19.07 | 2.422 | 9.182 | **22.24** | $3.0\cdot10^{-4}$ |
| $10^{9}$ | forward | 3.194 | 19.17 | 3.296 | 7.052 | **23.24** | $9.6\cdot10^{-3}$ |
| $10^{9}$ | backward | 3.192 | 19.15 | 3.303 | 6.705 | **22.15** | $1.4\cdot10^{-2}$ |

**Every product is at most 23.3, against the limit of 66.** The frame norm stays below 3.31 against 6. The inverse stays below $9.2\,T$, and below $7.06\,T$ at $10^9$ years, against $11\,T$.

**At $10^9$ years the forward inverse peaks at the end of the run.** The frame norm is largest early: at 12.8 million years forward and 6.6 million backward. Backward the inverse is largest early too, at 6.4 million years. Forward it reaches $6.76\,T$ at 13 million years and $7.05\,T$ at 983 million. By spans of $10^8$ years the maxima are

| Span of $10^8$ years | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $B$ forward | 3.30 | 2.95 | 2.63 | 2.37 | 2.10 | 2.12 | 2.36 | 2.68 | 2.95 | 3.29 |
| $C/T$ forward | 6.76 | 6.12 | 6.04 | 5.96 | 5.97 | 6.02 | 6.07 | 6.13 | 6.26 | 7.05 |
| $B$ backward | 3.30 | 3.00 | 2.69 | 2.36 | 2.40 | 2.45 | 2.52 | 2.66 | 2.94 | 3.23 |
| $C/T$ backward | 6.71 | 6.18 | 6.15 | 6.16 | 6.17 | 6.17 | 6.26 | 6.39 | 6.52 | 6.63 |

An earlier version of this note covered the first 850 million years and gave a forward product of 22.3. The last 150 million years raised it to 23.2. **A check that stops early can miss the largest value.**

**Between samples the inverse is larger.** The fit holds the sampled inverse at $8\,T$, or $6\,T$ at $10^9$ years. At every step it is 4% larger at $10^6$ years, 7% to 8% at $10^7$, 14% to 15% at $10^8$, and 18% forward and 12% backward at $10^9$. A cap on the proposed inverse needs this margin over the sampled value. The frame norm changes by 4% at most. SJSU HQ has since [measured the same effect](../../applications/sjsu/native/checkpoints/basis/watch/README.md) on its Taylor pilot: an inverse 23.5% above the sampled maximum inside 13 gaps.

**The two pilots lead to the same conditioning.** SJSU HQ reports sampled products of 19.4 at $10^8$ years, 19.9 at $2\cdot10^8$ and 20.6 at $3\cdot10^8$ from fits to its forward Taylor pilot. The sampled values here are 18.96 and 19.07 at $10^8$ years, and 19.17 and 19.15 at $10^9$.

The last column is the largest entry of $F^{-1}F-I$ for the transported pair. It measures rounding.

### The same basis on other flows

| Years | Direction | Flow | Dates tested | $B$ | $C/T$ | $BC/T$ |
|---|---|---|---|---:|---:|---:|
| $10^{8}$ | forward | ABA(8,6,4), half a year | every step | 2.3994 | 9.1311 | 21.91 |
| $10^{8}$ | forward | ABA(8,6,4), one year | every step | 2.7178 | 11.3491 | 30.85 |
| $10^{8}$ | forward | ABA(8,6,4), quarter of a year | every step | 2.3994 | 9.1320 | 21.91 |
| $10^{8}$ | forward | ABA(8,6,4), half a year | 20001 samples | 2.3699 | 8.0000 | 18.96 |
| $10^{8}$ | forward | Taylor pilot | 20001 samples | 2.3699 | 8.0025 | 18.96 |
| $10^{8}$ | forward | Taylor pilot | every quarter-year tick | 2.3994 | | |
| $10^{8}$ | backward | ABA(8,6,4), half a year | every step | 2.4220 | 9.1817 | 22.24 |
| $10^{8}$ | backward | ABA(8,6,4), one year | every step | 2.5415 | 10.8058 | 27.46 |
| $10^{8}$ | backward | ABA(8,6,4), quarter of a year | every step | 2.4224 | 9.1884 | 22.26 |
| $10^{8}$ | backward | ABA(8,6,4), half a year | 20001 samples | 2.3843 | 8.0000 | 19.07 |
| $10^{8}$ | backward | Taylor pilot | 20001 samples | 2.3845 | 8.0068 | 19.09 |
| $10^{8}$ | backward | Taylor pilot | every quarter-year tick | 2.4216 | | |
| $10^{9}$ | forward | ABA(8,6,4), half a year | every step | 3.2960 | 7.0522 | 23.24 |
| $10^{9}$ | forward | ABA(8,6,4), quarter of a year | every step | 3.2965 | 7.0478 | 23.23 |
| $10^{9}$ | forward | ABA(8,6,4), half a year | 20001 samples | 3.1943 | 6.0000 | 19.17 |
| $10^{9}$ | forward | Taylor pilot | 20001 samples | 3.1942 | 6.0893 | 19.45 |
| $10^{9}$ | forward | Taylor pilot | every quarter-year tick | 3.2965 | | |
| $10^{9}$ | backward | ABA(8,6,4), half a year | every step | 3.3033 | 6.7047 | 22.15 |
| $10^{9}$ | backward | ABA(8,6,4), quarter of a year | every step | 3.3034 | 6.7055 | 22.15 |
| $10^{9}$ | backward | ABA(8,6,4), half a year | 20001 samples | 3.1922 | 6.0000 | 19.15 |
| $10^{9}$ | backward | Taylor pilot | 20001 samples | 3.1922 | 6.1380 | 19.59 |
| $10^{9}$ | backward | Taylor pilot | every quarter-year tick | 3.3034 | | |

**A quarter-year step changes nothing.** At $10^8$ years the frame norm agrees to six digits forward and to $2\cdot10^{-4}$ backward, and the inverse norm to $10^{-4}$ and $7\cdot10^{-4}$. At $10^9$ years, over the whole run, the frame norm agrees to $2\cdot10^{-4}$ forward and $4\cdot10^{-5}$ backward, and the inverse norm to $6\cdot10^{-4}$ and $1.3\cdot10^{-4}$. The late forward peak of the inverse is there at both steps, near 983.5 million years.

**A one-year step does.** The same bases give products of 30.9 and 27.5 on the one-year flow of the same scheme. The one-year map has a slightly different torus through the same point, and the frame must follow the tangent space of the torus to a relative accuracy far below $1/T$. A basis should be fitted on a flow at least as accurate as the half-year one. Rounding does not have this effect: it perturbs the orbit along the way and leaves the map unchanged.

**The Taylor pilot agrees.** Run from the same basis for $10^8$ years, it reports the largest frame row sum over all $4\cdot10^8$ quarter-year ticks: 2.399391 forward and 2.421577 backward. This program gives 2.399391 and 2.422409 at a quarter-year step. The backward difference, $3\cdot10^{-4}$, occurs at the end of the run and has the size of the binary64 defect there. On the pilot's 20,001 samples the exact inverse of the frame, computed from the sampled matrices in 60-digit arithmetic, has norm $8.0025\cdot10^8$ forward and $8.0068\cdot10^8$ backward. The fit had placed it at $8.0000\cdot10^8$ on the samples of the symplectic flow. The pilot transports no inverse, so it gives no value of $C$ between samples. The gap monitor below does.

**At $10^9$ years the Taylor pilot gives the same frame norm.** Run from the two bases for the whole $10^9$ years, it reports the largest frame row sum over all $4\cdot10^9$ quarter-year ticks: 3.296526 forward, at 12.73 million years, and 3.303443 backward, at 6.58 million years. This program gives 3.296495 and 3.303442 at a quarter-year step, 9 and 0.6 parts per million away. SJSU HQ [restarted its own pilot](../../applications/sjsu/native/checkpoints/basis/billion/README.md#direct-checks-near-the-predicted-peaks) near the dates of these peaks, with a direct inverse at every quarter year. It finds the forward frame peak within 9.3 parts per million of the value here, the backward frame peak within 0.6 and the backward inverse peak within 3.1. The forward inverse peak near 983 million years lies beyond its saved calculations. The pilot records of this note reach it, in the next section.

**On the pilot's samples the inverse is 1.5% forward and 2.3% backward above the fit.** The sampled frame norm is 3.1942 and 3.1922, as on the symplectic flow. The exact inverse of the sampled frames has norm $6.089\cdot10^9$ and $6.138\cdot10^9$, both in the last tenth of the run. In the first tenth it is $6.001\cdot10^9$ and $6.002\cdot10^9$. The fit had held it at $6.000\cdot10^9$ on its own samples. Late in the run the two programs pass a given date at different points of the torus, as the next section shows, and the fit lowered the inverse at the points of its own samples.

### The billion-year bases on the Taylor pilot, vertex by vertex

[taylorcheck.py](../../applications/sjsu/conditioning/taylorcheck.py) runs the compiled [gap monitor](../../applications/sjsu/native/checkpoints/basis/watch/README.md) of SJSU HQ on the pilot records of this note. For each block of 50,000 years it restarts the pilot from the saved record, inverts the frame directly at every quarter-year vertex, and requires the next saved record byte for byte. The records come from the pilot that started from the proposed basis, so no change of basis enters. On this machine the monitor computes in binary64. Its values at the block maxima agree with the exact rational values that `watch.py` computes there to $2\cdot10^{-7}$.

| Direction | Basis | Blocks of 50,000 years | $B$ | at year | $C/T$ | at year | $BC/T$ | Symplectic flow, same blocks: $B$ | $C/T$ | its largest $C/T$ in the other blocks |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| forward | as fitted | 20000 of 20000 | 3.2965 | 12727669.25 | 7.0708 | 983347889.25 | **23.31** | 3.2965 | 7.0478 | none left |
| forward | adjusted | 1248 of 20000 | 3.2897 | 12727669.25 | 6.5634 | 993240832.00 | **21.59** | 3.2897 | 6.5787 | 6.3870 |
| backward | as fitted | 20000 of 20000 | 3.3034 | 6583709.25 | 6.7060 | 6203736.75 | **22.15** | 3.3034 | 6.7055 | none left |
| backward | adjusted | 3097 of 20000 | 3.3156 | 6579173.25 | 6.5470 | 986552404.75 | **21.71** | 3.3156 | 6.5197 | 6.3298 |

**Forward: a frame of 3.2965 and an inverse of $7.071\cdot10^9$, a product of 23.31.** The frame peak is the early one. The inverse peak is the late one, at 983.35 million years, which the saved calculations of SJSU HQ do not reach. The symplectic flow gave $7.048\cdot10^9$ there at a quarter-year step and $7.052\cdot10^9$ at a half-year step, 0.3% less.

**Backward: 3.3034 and $6.706\cdot10^9$, a product of 22.15.** Both peaks are early, at 6.58 and 6.20 million years. The inverse agrees with the symplectic flow to $6\cdot10^{-5}$: 6.70596 against 6.70554.

**These are maxima over every quarter-year vertex of the whole run**, $4\cdot10^9$ of them in each direction. An earlier version of this page checked 630 blocks forward and 1,188 backward, chosen on the symplectic flow. No other block exceeds their maxima, in the frame, in the inverse, or in any of the twelve rows of the inverse. The other blocks have an inverse of at most $6.55\,T$ forward and $6.39\,T$ backward and a frame of at most 3.20. In a block the pilot's largest inverse exceeds that of the symplectic flow by at most 0.7% forward and 0.5% backward. For the adjusted bases the frame was checked on the blocks listed. Their inverse follows for the whole run from the row maxima, as a later section explains.

**Late in the run the two programs are at different points of the torus.** The positions of the planets agree to $2\cdot10^{-4}$ AU at $10^7$ years and to 0.01 AU at $10^8$. They differ by 0.2 to 0.3 AU at $5\cdot10^8$ years and by 0.8 to 1.0 AU at $10^9$, in both directions and at both step sizes. The difference grows like $t^2$. The symplectic program loses energy at a constant rate: $3.7\cdot10^{-11}$ of it after $10^8$ years and $3.6\cdot10^{-10}$ after $10^9$ at a half-year step, and $5\cdot10^{-10}$ after $10^9$ at a quarter-year step. More steps lose more, so this is a bias of binary64 rounding and not an error of the scheme. A mean motion that drifts at a constant rate displaces a planet by an amount proportional to $t^2$. For Jupiter the measured loss gives 0.14 radians at $10^9$ years, or 0.7 AU. The Taylor pilot holds the state in 96-bit fixed point. Its records have the same energy at six dates between the epoch and $10^9$ years to $5\cdot10^{-16}$, the accuracy of that comparison. The two binary64 programs of this note with the same scheme and step, the one for the bases and the one for the charts, end 0.04 to 0.07 AU apart.

**So the frames can be compared block by block and not date by date.** On a common date the two frames differ by 0.14% of the frame norm in the first tenth of the run and by up to 13% forward and 14% backward in the last. Over a block of 50,000 years both programs cover the same part of the torus. The next table gives the ratio of the block maxima, pilot over symplectic flow at a quarter-year step, for the tenths of the run with at least 20 blocks checked. It and the table above also hold the adjusted bases of a later section, on selected blocks.

| Direction | Basis | Tenth of the run | Blocks | $B$ | $C$ |
|---|---|---:|---:|---|---|
| forward | as fitted | 1 | 2000 | 0.9998 1.0001 1.0002 | 0.9999 1.0002 1.0005 |
| forward | as fitted | 2 | 2000 | 0.9993 1.0002 1.0005 | 1.0002 1.0006 1.0014 |
| forward | as fitted | 3 | 2000 | 0.9982 0.9993 1.0008 | 1.0001 1.0010 1.0017 |
| forward | as fitted | 4 | 2000 | 0.9972 0.9983 1.0008 | 0.9991 1.0005 1.0015 |
| forward | as fitted | 5 | 2000 | 0.9928 0.9969 0.9995 | 0.9978 0.9995 1.0010 |
| forward | as fitted | 6 | 2000 | 0.9906 0.9957 1.0020 | 0.9969 0.9985 1.0000 |
| forward | as fitted | 7 | 2000 | 0.9907 0.9965 1.0019 | 0.9949 0.9974 0.9992 |
| forward | as fitted | 8 | 2000 | 0.9941 0.9961 0.9969 | 0.9924 0.9959 1.0022 |
| forward | as fitted | 9 | 2000 | 0.9937 0.9958 0.9977 | 0.9881 0.9941 1.0025 |
| forward | as fitted | 10 | 2000 | 0.9913 0.9958 0.9980 | 0.9874 1.0032 1.0074 |
| forward | adjusted | 1 | 544 | 1.0000 1.0000 1.0002 | 0.9999 1.0000 1.0003 |
| forward | adjusted | 9 | 154 | 0.9957 0.9959 0.9967 | 0.9893 0.9905 0.9920 |
| forward | adjusted | 10 | 546 | 0.9951 0.9967 1.0011 | 0.9875 0.9897 1.0060 |
| backward | as fitted | 1 | 2000 | 0.9996 0.9999 1.0000 | 0.9999 1.0002 1.0004 |
| backward | as fitted | 2 | 2000 | 0.9988 0.9995 0.9998 | 0.9991 0.9998 1.0006 |
| backward | as fitted | 3 | 2000 | 0.9976 0.9988 1.0003 | 0.9977 0.9989 1.0007 |
| backward | as fitted | 4 | 2000 | 0.9973 1.0003 1.0009 | 0.9965 0.9981 1.0008 |
| backward | as fitted | 5 | 2000 | 0.9991 1.0006 1.0017 | 0.9944 0.9973 1.0009 |
| backward | as fitted | 6 | 2000 | 0.9986 1.0007 1.0024 | 0.9926 0.9963 1.0009 |
| backward | as fitted | 7 | 2000 | 0.9975 1.0008 1.0030 | 0.9906 0.9957 1.0003 |
| backward | as fitted | 8 | 2000 | 0.9956 1.0005 1.0032 | 0.9895 0.9949 1.0000 |
| backward | as fitted | 9 | 2000 | 0.9941 0.9993 1.0034 | 0.9880 0.9935 0.9988 |
| backward | as fitted | 10 | 2000 | 0.9890 0.9955 1.0031 | 0.9846 0.9925 1.0051 |
| backward | adjusted | 1 | 1423 | 1.0000 1.0001 1.0002 | 0.9999 1.0001 1.0003 |
| backward | adjusted | 2 | 454 | 0.9999 1.0001 1.0003 | 0.9996 0.9999 1.0002 |
| backward | adjusted | 9 | 135 | 0.9937 0.9974 1.0016 | 0.9871 0.9909 0.9950 |
| backward | adjusted | 10 | 1059 | 0.9904 0.9960 1.0010 | 0.9803 0.9881 1.0098 |

**Late in the run the inverse is known to about 1%.** The monitor can also form the inverse from the symplectic form, as $K^{-1}F^{\mathsf T}\Omega$ with the constant matrix $K=F^{\mathsf T}\Omega F$ of the epoch. For an exactly transported frame the two inverses are equal. On the frame of the pilot they are not:

| Direction | Block from year | $C/T$, direct inverse | $C/T$, inverse from the symplectic form | Largest relative difference of the two norms | Largest norm of the difference of the two inverses, over $C$ | Relative defect of $F^{\mathsf T}\Omega F$ |
|---|---:|---:|---:|---:|---:|---:|
| forward | 0 | 6.2905 | 6.2905 | $6.7\cdot10^{-6}$ | $7.7\cdot10^{-6}$ | $1.4\cdot10^{-9}$ |
| forward | 100000000 | 6.1026 | 6.1001 | $4.6\cdot10^{-4}$ | $5.3\cdot10^{-4}$ | $5.1\cdot10^{-8}$ |
| forward | 200000000 | 5.9757 | 5.9685 | $1.6\cdot10^{-3}$ | $2.3\cdot10^{-3}$ | $1.6\cdot10^{-7}$ |
| forward | 400000000 | 5.8414 | 5.8304 | $4.1\cdot10^{-3}$ | $4.9\cdot10^{-3}$ | $2.0\cdot10^{-7}$ |
| forward | 600000000 | 5.8405 | 5.8210 | $4.5\cdot10^{-3}$ | $8.7\cdot10^{-3}$ | $3.4\cdot10^{-7}$ |
| forward | 800000000 | 5.7131 | 5.7208 | $9.8\cdot10^{-3}$ | $1.1\cdot10^{-2}$ | $4.8\cdot10^{-7}$ |
| forward | 983300000 | 7.0708 | 7.0175 | $9.3\cdot10^{-3}$ | $1.2\cdot10^{-2}$ | $5.4\cdot10^{-7}$ |
| forward | 999950000 | 6.3769 | 6.3748 | $6.3\cdot10^{-3}$ | $1.2\cdot10^{-2}$ | $5.5\cdot10^{-7}$ |
| backward | 0 | 6.2959 | 6.2959 | $2.7\cdot10^{-6}$ | $8.2\cdot10^{-6}$ | $1.2\cdot10^{-9}$ |
| backward | 6200000 | 6.7060 | 6.7056 | $6.2\cdot10^{-5}$ | $6.3\cdot10^{-5}$ | $9.2\cdot10^{-9}$ |
| backward | 100000000 | 6.0795 | 6.0781 | $2.4\cdot10^{-4}$ | $2.4\cdot10^{-4}$ | $6.0\cdot10^{-8}$ |
| backward | 200000000 | 6.0015 | 5.9996 | $3.5\cdot10^{-4}$ | $5.9\cdot10^{-4}$ | $8.1\cdot10^{-8}$ |
| backward | 400000000 | 5.9336 | 5.9305 | $6.0\cdot10^{-4}$ | $1.6\cdot10^{-3}$ | $7.1\cdot10^{-8}$ |
| backward | 600000000 | 6.0517 | 6.0536 | $7.3\cdot10^{-4}$ | $2.6\cdot10^{-3}$ | $9.2\cdot10^{-8}$ |
| backward | 800000000 | 6.1495 | 6.1498 | $1.1\cdot10^{-3}$ | $3.6\cdot10^{-3}$ | $1.1\cdot10^{-7}$ |
| backward | 999950000 | 6.1874 | 6.1916 | $1.3\cdot10^{-3}$ | $4.0\cdot10^{-3}$ | $1.9\cdot10^{-7}$ |

In the first block the two inverses agree to $8\cdot10^{-6}$, the accuracy of a binary64 inversion of these matrices. The difference then grows with time, to 1.2% of $C$ forward and 0.4% backward. At the late forward peak the direct inverse has norm $7.071\,T$ and the inverse from the form $7.018\,T$. The symplectic program, which transports the inverse itself, gave $7.048\,T$. A change of $10^{-12}$ in the frame moves an inverse of norm $7\cdot10^9$ by 1%, and both programs carry the tangent map in binary64, the pilot with a compensated sum and the symplectic program without. The defect $10^{-2}$ of $F^{-1}F-I$ in the first table is the same effect. SJSU HQ [found](../../applications/sjsu/native/checkpoints/basis/watch/README.md#direct-inversion-and-the-skew-form) a relative difference of $7.4\cdot10^{-4}$ between the two norms on its 13 gaps in the first $10^8$ years. **So the forward inverse lies between $7.02\,T$ and $7.07\,T$, and the product between 23.1 and 23.3.** The backward maximum is early, where all values agree to $6\cdot10^{-5}$. Late in the backward run both programs stay below $6.63\,T$. A sharper value late in the run needs a tangent map in extended precision.

### On the gap monitor of SJSU HQ

The [monitor](../../applications/sjsu/native/checkpoints/basis/watch/README.md) restarts the forward Taylor pilot of $10^8$ years inside 13 gaps of 25,000 years. It reports the largest frame and inverse row sums over every quarter-year vertex of a gap, with a direct inverse, for any supplied basis. The selection there emphasizes difficult dates, among them the first and last gaps and the neighbours of the sampled maxima. [watchcheck.py](../../applications/sjsu/conditioning/watchcheck.py) runs it for `axes_fwd_1e8.txt` and for the two bases of that page.

| Gaps | Basis | $B$ | $C/T$ | $BC/T$ |
|---|---|---:|---:|---:|
| Seven used for the adjustment there | this note, unchanged | 2.25804 | 9.08930 | 20.5240 |
| Same seven | stored | 2.49669 | 9.88523 | 24.6803 |
| Same seven | stored, adjusted | 2.21011 | 9.60001 | 21.2171 |
| Six left out there | this note, unchanged | 2.19226 | 9.12182 | 19.9974 |
| Same six | stored | 2.53378 | 9.84457 | 24.9439 |
| Same six | stored, adjusted | 2.24281 | 9.64646 | 21.6352 |
| All 13 | this note, unchanged | 2.25804 | 9.12182 | **20.5975** |
| All 13 | stored | 2.53378 | 9.88523 | **25.0470** |
| All 13 | stored, adjusted | 2.24281 | 9.64646 | **21.6352** |

**The rows for the two stored bases reproduce the published ones.** The products agree to all six printed digits. The monitor ran here with 53-bit significands, against 64 on the published run.

**The basis of this note needs no adjustment on these gaps.** Its product is 20.60, against 25.05 for the stored basis and 21.64 after the adjustment of column lengths. Its frame stays below 2.26 and its inverse below $9.13\,T$. No gap was used to fit it. It was fitted on 20,001 samples of the symplectic flow.

**Gap by gap the two programs agree.** Over the same years the symplectic flow at a quarter-year step gives the same $B$ to $5\cdot10^{-4}$ and the same $C$ to $3.4\cdot10^{-4}$ in every gap. At a half-year step $C$ is lower by up to 0.3%, since that flow visits half the vertices. The Taylor pilot thus confirms the values of $C$ between samples wherever it was restarted.

**The gaps do not contain the largest frame norm.** Over the whole run $B$ is 2.399, reached at 2.67 million years, and $C$ is $9.132\,T$, reached at 99.9 million years. The product over the whole run is 21.91. The 13 gaps cover 0.325% of the run. The every-step pass of the symplectic flow covers all of it, in both directions.

**The billion-year forward basis on the same gaps.** The gaps lie in the first tenth of its run. The monitor gives a frame of at most 3.039 and an inverse of at most $6.092\cdot10^9$ there. The half-year pass of this note records its maxima over blocks of 50,000 years, twice the length of a gap. The maximum of the block around a gap is never more than 0.2% below the monitor's value for that gap.

### Column lengths adjusted on every-step maxima

The fit bounds the inverse on the samples: at $8.00\,T$ for $10^8$ years. Between samples the twelve rows of the inverse rise by different amounts. Over every step of the forward run they peak between $8.22\,T$ and $9.13\,T$, and the largest sets $C$.

[adjust.py](../../applications/sjsu/conditioning/adjust.py) multiplies column $j$ of the epoch frame by the every-step maximum of row $j$ of the inverse, divided by the geometric mean of the twelve maxima. Row $j$ of the inverse is divided by the same factor at every date, so every row then peaks at the geometric mean. For fixed column directions and a fixed frame scale no choice gives a smaller $C$, because $B$ increases with every column factor. This is the adjustment of the [gap monitor](../../applications/sjsu/native/checkpoints/basis/watch/README.md) page, with maxima over every step of the whole run in place of seven gaps. The new $C$ follows from the old run. The new $B$ does not, so each adjusted frame was transported again and tested at every step.

| Years | Direction | Column factors | Before: $B$ | $C/T$ | $BC/T$ | After: $B$ | $C/T$ | $BC/T$ | After, quarter-year step |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| $10^{8}$ | forward | 0.961 to 1.068 | 2.3994 | 9.1320 | 21.91 | 2.3972 | 8.5481 | **20.49** | 20.50 |
| $10^{8}$ | backward | 0.960 to 1.078 | 2.4224 | 9.1884 | 22.26 | 2.4085 | 8.5251 | **20.53** | 20.53 |
| $10^{9}$ | forward | 0.938 to 1.079 | 3.2965 | 7.0522 | 23.25 | 3.2891 | 6.5418 | **21.52** | 21.64 |
| $10^{9}$ | backward | 0.963 to 1.031 | 3.3034 | 6.7055 | 22.15 | 3.3155 | 6.5148 | **21.60** | 21.62 |

**At $10^8$ years the product falls to 20.5 in both directions.** The inverse falls by 6.4% and 7.2%, to the values the rule predicted: $8.5481\,T$ forward and $8.5239\,T$ backward. The frame norm does not rise. It falls by 0.1% and 0.6%.

**On the gap monitor the adjusted forward basis gives 19.17.** The monitor is the Taylor pilot of SJSU HQ with a direct inverse at every quarter-year vertex of its 13 gaps.

| Gaps | Basis | $B$ | $C/T$ | $BC/T$ |
|---|---|---:|---:|---:|
| Seven used for the adjustment there | this note, adjusted | 2.24274 | 8.54806 | 19.1711 |
| Six left out there | this note, adjusted | 2.17765 | 8.54883 | 18.6163 |
| All 13 | this note, adjusted | 2.24274 | 8.54883 | **19.1728** |
| All 13 | this note, unchanged | 2.25804 | 9.12182 | 20.5975 |
| All 13 | stored, adjusted | 2.24281 | 9.64646 | 21.6352 |

**The monitor finds the predicted inverse.** Its largest inverse row sum is $8.5488\,T$. The symplectic flow gave $8.5481\,T$ at a half-year step and $8.5496\,T$ at a quarter-year step for the whole run. The frame norm on the gaps is the same as that of the stored basis after its adjustment, and the inverse is 11% lower. No gap was used here: the factors come from the every-step maxima of the symplectic flow over the whole run.

**At $10^9$ years the product falls to 21.5 forward and 21.6 backward**, from 23.2 and 22.2, at every half-year step of the whole run. The inverse falls by 7.2% forward and 2.8% backward, to $6.542\cdot10^9$ and $6.515\cdot10^9$. The rule predicted $6.533\cdot10^9$ and $6.502\cdot10^9$. The twelve rows of the inverse now peak within 0.8% of one another, where the rule makes them equal. Differences of that size are expected: the binary64 defect of these two runs is $1.5\cdot10^{-2}$ and $1.3\cdot10^{-2}$. The frame norm falls by 0.2% forward and rises by 0.4% backward.

**A quarter-year step over the whole run gives 21.64 forward and 21.62 backward.** The frame norm agrees with the half-year run to $2\cdot10^{-4}$ forward and $3\cdot10^{-5}$ backward. The inverse is 0.56% larger forward, $6.579\cdot10^9$, and 0.08% larger backward, $6.520\cdot10^9$. Both differences are within the binary64 defect of the runs. The forward one is nine times that of the unadjusted basis, 0.06%, for a reason that the row maxima show. Between the two steps single rows of the unadjusted forward inverse move by up to 1.4%, and the row that sets $C$ happens to move by 0.06%. The adjustment makes the twelve maxima equal on the half-year run, so at another step whichever row rises most sets $C$: row 1 forward, 0.7% above the other rows.

**On the Taylor pilot the adjusted bases give 21.59 forward and 21.71 backward.** The pilot started from the fitted bases, and the monitor evaluates the adjusted frame on the same records through its change of basis. At every quarter-year vertex of 1,248 forward and 3,097 backward blocks, 869 million vertices, the frame is at most 3.2897 and 3.3156 and the directly inverted frame at most $6.563\cdot10^9$ and $6.547\cdot10^9$. The rows are in the table of the Taylor pilot above. The symplectic flow gave 21.52 and 21.60 at a half-year step and 21.64 and 21.62 at a quarter-year step. Both maxima, in the blocks from 993.2 and 986.55 million years, equal the values that the row maxima of the fitted bases on the pilot give for these column factors, so the two evaluations confirm each other. Backward the pilot's inverse is 0.4% above the larger value of the symplectic flow, which the comparison with the designs uses. With it the scale windows of the designs begin 0.4% higher and the largest radius is 0.7% smaller. Forward the designs already use a larger value. The blocks are those in which the symplectic flow, at either step, comes within 3% of its largest inverse or frame norm. **For the inverse the selection no longer matters.** The pass over the whole run recorded the largest sum of every row of the fitted inverse, and the column factors divide those rows. So the largest adjusted inverse over all $4\cdot10^9$ vertices is known: $6.563\cdot10^9$ and $6.547\cdot10^9$, the values found on the selected blocks, and at most $6.39\,T$ and $6.33\,T$ in the others. The adjusted frame norm has no such rule. In the blocks left out it is known from the symplectic flow only.

**On the gap monitor the adjusted billion-year forward basis gives 19.47**: a frame of at most 3.009 and an inverse of at most $6.469\cdot10^9$. The unadjusted basis gives 3.039 and $6.092\cdot10^9$ on the same gaps, a product of 18.51. The 13 gaps lie in the first tenth of the run. The adjustment raises the inverse there and lowers it at the late peak near 983 million years, which no gap covers. No gap value exceeds the every-step maximum of the 50,000-year block around it in the run of this note by more than 0.2%.

**The chart of an adjusted basis.** In the new coordinates each entry of the curvature tensor is multiplied by its two column factors. So $H$ changes by at most the square of the largest factor, 1.14 forward at $10^8$ years, and the tensor has to be fitted again. [refit.py](../../applications/sjsu/conditioning/refit.py) rewrites the kept samples of a first chart pass in the adjusted frame and fits the tensor there, without integrating. A pass at every step then starts from the restart records of that first pass, rewritten in the same way.

**At $10^8$ years the adjusted bases have the same curvature: 0.284 forward and 0.307 backward at every step**, against 0.282 and 0.316. The fit on the samples had predicted 0.276 and 0.292. The product $C^2H$, which a common scale leaves unchanged, falls by 12% forward and 16% backward. The largest radius that the scalar test of design `100` admits rises from $1.3\cdot10^{-19}$ to $1.5\cdot10^{-19}$ in both directions.

**At $10^9$ years the adjusted bases give 0.633 forward and 0.526 backward at every step**, against 0.622 and 0.547. The fit on the samples had predicted 0.593 and 0.491, so the pass at every step found 7% more, as it did for the bases as fitted. $C^2H$ falls by 12% forward and 9% backward. The largest radius that the scalar test of design `1000` admits rises from $1.19\cdot10^{-21}$ to $1.32\cdot10^{-21}$ forward and from $1.30\cdot10^{-21}$ to $1.36\cdot10^{-21}$ backward. That test takes the larger inverse of the two step sizes, so the forward gain already carries the 0.56% of the quarter-year step.

**No other choice of column lengths gives a smaller $C^2H$.** Multiply the columns of an adjusted frame by further positive factors and let $\lambda$ be the smallest. The inverse row of that column rises to $C/\lambda$, because every row had the same maximum $C$. Each entry of the chart is multiplied by two of the factors, so by at least $\lambda^2$, whatever the tensor. So $H$ falls at most by the factor $\lambda^2$, and $C^2H$ does not fall. The argument holds for maxima over any set of dates. It concerns the lengths of the columns only, not their directions.

The adjusted bases are `results/adjusted_*.json`, in the format of the basis files with the factors under `adjusted`, and `results/axes_*_adjusted.txt` as matrices for `axes.py`. The sampled fits are in `results/refit_*.json`, the charts measured at every step in `results/curvature_*_adjusted.json` and, for the quadratic driver, `results/chart_*_adjusted.pin`.

### The proposals

A basis file `results/basis_*.json` holds the frame twice. `integers` is $F(0)\cdot2^{60}$ in the coordinates $(q,v)$ with ordinary velocity signs. This is the `axes` array that `balance.fit` returns and `coarse.py` shifts by 36 bits, and it is what the Taylor pilot reads. `integers_checkpoint_convention` has the velocity rows negated for the backward direction, as the checkpoint tables store it. `crosscheck.py frame` writes the file the pilot takes, and `crosscheck.py run` runs the pilot from it in restartable pieces.

The billion-year proposals are `basis_fwd_1e9.json` and `basis_bwd_1e9.json`. For the first-order plan `Giga.billion` they can be used as they stand. For the quadratic designs `1000` and `1000staged` the frame needs a scalar factor, discussed below.

### The same bases as input for `axes.py`

The [test of a supplied basis](../../applications/sjsu/native/checkpoints/basis/README.md) reads a plain matrix of 144 integers, the frame at the epoch times $2^{60}$ with ordinary velocity signs. [export_axes.py](../../applications/sjsu/conditioning/export_axes.py) writes the `integers` of each basis in that form as `results/axes_*.txt`. Its `--check` option runs the exact calculation `axes_exact.py` on the 11 samples stored with that test. They come from a forward Taylor pilot and lie 10 million years apart.

| Basis | Largest frame row sum | Year | Largest inverse row sum | Year |
|---|---:|---:|---:|---:|
| `axes_fwd_1e8.txt`, fitted here for $10^8$ years | 2.2417 | 0 | 743,314,054 | 0 |
| the basis stored with the test, fitted for $10^8$ years | 2.2640 | 100,000,000 | 742,382,070 | 90,000,000 |
| `axes_fwd_1e9.txt`, fitted here for $10^9$ years | 3.0198 | 0 | 5,569,078,111 | 50,000,000 |

**Eleven samples test the format and little else.** They show that the files are read as intended and that the two fits for $10^8$ years are of the same quality. The denser comparison needs a saved pilot that started from the demo frame, which `axes.py` requires. The Taylor pilot runs made here started from the proposed bases, so `axes.py` does not accept them. SJSU HQ has such pilots: forward to 387 million years and both ways to 100 million. From `applications/sjsu/native`, with `snapshots` set to a saved forward pilot, the test of the billion-year basis is

```sh
python3 checkpoints/axes.py inspect --side F --million-years 1000 \
    --axes ../conditioning/results/axes_fwd_1e9.txt --snapshots "$snapshots" --guard 1.15
```

With `--cache` and `--out` the same command prepares a correction run from the supplied basis.

## One quadratic chart for a whole run

The [quadratic designs](../../applications/sjsu/native/quadratic/README.md) write a nearby point as $x(t)+F(t)w+Z(t)[w,w]$. Their norm $H$ is the largest absolute row sum of $Z$ over positions and velocities, with each off-diagonal pair counted twice. The chart at the epoch is free: adding $F(t)W$ for a constant $W$ gives another solution. The [quadratic driver](../../applications/sjsu/native/tensor/README.md) fitted $W$ over 32 years and brought $H$ from 20 down to 0.21. Over [2,500 years](../../applications/sjsu/native/tensor/block/README.md) the unadjusted forward peak exceeded 1,500 and the fitted one stayed below 0.475. The driver's page states that no estimate guarantees one initial chart for an entire long trajectory. This section measures that.

[sjsu_curvature.cpp](../../applications/sjsu/conditioning/sjsu_curvature.cpp) transports $Z$ through the same symplectic map. Each factor $m$ of the map acts by $Z\mapsto Dm\,Z+\tfrac12D^2m[Y,Y]$. The second derivative of the Kepler factor comes from second-order dual numbers, with two Newton steps in dual arithmetic for Kepler's equation. Two checks support it.

- **Against central differences of the tangent map** over 200 years: agreement to $1.3\cdot10^{-8}$ of the largest entry.
- **Against the saved diagnostics of the driver's example.** From the driver's own billion-year frame and $Z(0)=0$, the largest $H$ over the 129 quarter-year vertices of the first 32 years is 19.975320108087 here and 19.975320108089 there forward, and 18.826005817388 against 18.826005817389 backward. The least-squares chart agrees with the driver's stored integers entry by entry to $3\cdot10^{-8}$, including the reversed velocity rows of the backward file.

[curvature.py](../../applications/sjsu/conditioning/curvature.py) fits $W$ over 10,001 samples of a pass. It starts from least squares and then lowers the largest row sum by reweighting. It transports again from the fitted chart and stops when the new $H$ is within 20% of the sampled value the fit predicted. Beyond $10^7$ years the first pass starts from the chart of the shorter horizon, rewritten in the new frame. **The reported $H$ is the maximum over every step of the last pass.**

| Years | Direction | $B$ | $C/T$ | $H$ every step | $H/B^2$ | Sampled $H$ the fit predicted | $H$ by tenths of the run |
|---|---|---:|---:|---:|---:|---:|---|
| $10^{6}$ | forward | 1.304 | 8.284 | **0.154** | 0.0906 | 0.129 | 0.14 0.13 0.12 0.11 0.11 0.10 0.09 0.11 0.13 0.15 |
| $10^{6}$ | backward | 1.269 | 8.214 | **0.145** | 0.0902 | 0.141 | 0.13 0.12 0.11 0.10 0.10 0.10 0.10 0.10 0.12 0.15 |
| $10^{7}$ | forward | 2.093 | 8.628 | **0.278** | 0.0634 | 0.244 | 0.25 0.24 0.22 0.21 0.22 0.24 0.23 0.24 0.24 0.28 |
| $10^{7}$ | backward | 2.170 | 8.532 | **0.466** | 0.0990 | 0.437 | 0.47 0.45 0.41 0.38 0.36 0.40 0.41 0.41 0.39 0.37 |
| $10^{8}$ | forward | 2.399 | 9.131 | **0.282** | 0.0489 | 0.274 | 0.27 0.24 0.19 0.21 0.19 0.22 0.18 0.21 0.24 0.28 |
| $10^{8}$ | forward, adjusted | 2.397 | 8.548 | **0.284** | 0.0494 | 0.276 | 0.27 0.24 0.19 0.21 0.19 0.22 0.19 0.21 0.24 0.28 |
| $10^{8}$ | backward | 2.422 | 9.182 | **0.316** | 0.0538 | 0.301 | 0.26 0.23 0.20 0.18 0.17 0.17 0.17 0.19 0.23 0.32 |
| $10^{8}$ | backward, adjusted | 2.408 | 8.525 | **0.307** | 0.0529 | 0.292 | 0.26 0.23 0.20 0.18 0.17 0.16 0.16 0.18 0.22 0.31 |
| $10^{9}$ | forward | 3.296 | 7.052 | **0.622** | 0.0573 | 0.582 | 0.62 0.56 0.54 0.54 0.59 0.59 0.57 0.57 0.56 0.57 |
| $10^{9}$ | forward, adjusted | 3.289 | 6.542 | **0.633** | 0.0585 | 0.593 | 0.63 0.56 0.54 0.56 0.61 0.60 0.58 0.57 0.56 0.59 |
| $10^{9}$ | backward | 3.303 | 6.705 | **0.547** | 0.0501 | 0.510 | 0.41 0.35 0.31 0.26 0.28 0.31 0.34 0.38 0.44 0.55 |
| $10^{9}$ | backward, adjusted | 3.315 | 6.515 | **0.526** | 0.0479 | 0.491 | 0.41 0.35 0.30 0.26 0.23 0.25 0.28 0.35 0.43 0.53 |

**$H$ stays below 0.5 at every step of the eight runs up to $10^8$ years, and reaches 0.62 forward and 0.55 backward over $10^9$, or 0.63 and 0.53 with adjusted column lengths.** The rows marked adjusted are the bases with [adjusted column lengths](#column-lengths-adjusted-on-every-step-maxima). It varies little along a run. Over $10^8$ years the maxima of successive tenths lie between 0.17 and 0.32. Over $10^9$ years they lie between 0.54 and 0.63 forward and between 0.23 and 0.55 backward.

**The fit matters, the horizon hardly does.** From $Z(0)=0$ the norm reaches $3\cdot10^5$ over $10^6$ years and $7\cdot10^6$ over $10^7$. A chart fitted over $10^7$ years and continued to $10^8$ reaches 13 forward and 6 backward. Refitted over $10^8$ years it gives 0.28 and 0.32. The scale-free ratio $H/B^2$ is 0.09 at $10^6$ years, 0.05 at $10^8$, and 0.06 forward and 0.05 backward at $10^9$.

**Least squares alone is not always enough.** At $10^7$ years backward the least-squares chart has a sampled $H$ of 0.92. Reweighting toward the largest row sums brings it to 0.44 on the same samples, and the next pass measured 0.47 at every step. In the other five runs the two fits differ by less than 6%. The fit of the [parallel driver](../../applications/sjsu/native/tensor/CLUSTER.md) minimizes the sum of squares. Over $10^9$ years forward least squares gives a sampled 0.706 and the reweighted fit 0.582.

**The reweighted fit is within a few per cent of the best possible.** The largest row sum over a subset of the sampled rows is at most the largest over all of them. So the exact minimum over $W$ on a subset, which is a linear program, is a floor for every tensor on all samples. [chartbound.py](../../applications/sjsu/conditioning/chartbound.py) solves it for the 250 rows with the largest sums under the fitted tensor.

| Years | Direction | Least squares | Reweighted fit | Floor for any tensor | Fit over floor |
|---|---|---:|---:|---:|---:|
| $10^{8}$ | forward | 0.275 | 0.274 | 0.258 | 1.063 |
| $10^{8}$ | backward | 0.303 | 0.301 | 0.284 | 1.060 |
| $10^{9}$ | forward | 0.706 | 0.582 | 0.574 | 1.014 |
| $10^{9}$ | backward | 0.512 | 0.510 | 0.492 | 1.035 |

All values are sampled $H$ on the first pass of each run, in `results/chartbound_*.json`. **A better tensor cannot lower the billion-year $H$ by more than 4%.** A lower $H$ needs other column directions in the frame.

**Every step against samples.** The fit predicts $H$ on 10,001 samples, and on 20,001 at $10^9$ years. The next pass found 3% to 20% more at every step. At $10^9$ years it found 7% more in both directions.

**A pass in pieces reproduces a sequential pass.** For $10^9$ years every pass after the first runs as 40 pieces that start from restart records of the first pass. The $10^8$ runs were repeated that way. The second pass gave $H=0.28179$ forward and $0.31574$ backward, against 0.28178 and 0.31574 from the sequential runs of the table: within $3\cdot10^{-5}$. The maxima of single tenths of the run differ by up to 0.7% and those of single rows by up to 1.6%. The first passes of the two runs are both sequential, come from two builds of the program, and already differ by $10^{-5}$ in $H$. So the differences reflect the rounding of the first pass, which the fit carries into the second, and not the cutting into pieces. At $10^6$ years, with one build and one tensor, pieces and a sequential pass agreed to $2\cdot10^{-7}$. The comparison is in `results/pieces_check_1e8.json`.

### Against the designs

The designs cap three norms at every quarter-year vertex: the frame, the proposed inverse and the curvature. The caps are 2.5, $9.99\,T$ and 0.5 for the tight designs `10`, `100` and `1000`. They are 3, $9.99\,T$ and 1 for the [staged designs](../../applications/sjsu/native/tensor/STAGES.md), and 6, $11\,T$ and 3 for `broad`. Multiplying $F$ by $s$ and $Z$ by $s^2$ changes the three norms to $sB$, $C/s$ and $s^2H$. [designs.py](../../applications/sjsu/conditioning/designs.py) takes the caps and the scalar test from the designs' own calculators, [budget.py](../../applications/sjsu/native/quadratic/budget.py) and [stages.py](../../applications/sjsu/native/quadratic/stages.py), and substitutes the measured norms.

| Years | Direction | $B$ | $C/T$ | $H$ | Design | Caps $B$, $C/T$, $H$ | Scale window | Largest $H$ the caps allow | Fits | Design radius | Largest radius, same test |
|---|---|---:|---:|---:|---|---|---|---:|---|---:|---:|
| $10^{7}$ | forward | 2.093 | 8.628 | 0.278 | `10` | 2.5, 9.99, 0.5 | 0.864 to 1.194 | 0.67 | yes | $1\cdot10^{-17}$ | $1.7\cdot10^{-17}$ |
| $10^{7}$ | forward | 2.093 | 8.628 | 0.278 | `10staged` | 3, 9.99, 1 | 0.864 to 1.433 | 1.34 | yes | $1\cdot10^{-17}$ |  |
| $10^{7}$ | backward | 2.170 | 8.532 | 0.466 | `10` | 2.5, 9.99, 0.5 | 0.854 to 1.152 | 0.69 | yes | $1\cdot10^{-17}$ | $1.6\cdot10^{-17}$ |
| $10^{7}$ | backward | 2.170 | 8.532 | 0.466 | `10staged` | 3, 9.99, 1 | 0.854 to 1.382 | 1.37 | yes | $1\cdot10^{-17}$ |  |
| $10^{8}$ | forward | 2.399 | 9.132 | 0.282 | `100` | 2.5, 9.99, 0.5 | 0.914 to 1.042 | 0.60 | yes | $1\cdot10^{-19}$ | $1.3\cdot10^{-19}$ |
| $10^{8}$ | forward | 2.399 | 9.132 | 0.282 | `100staged` | 3, 9.99, 1 | 0.914 to 1.250 | 1.20 | yes | $1\cdot10^{-19}$ |  |
| $10^{8}$ | forward, adjusted | 2.397 | 8.550 | 0.284 | `100` | 2.5, 9.99, 0.5 | 0.856 to 1.043 | 0.68 | yes | $1\cdot10^{-19}$ | $1.5\cdot10^{-19}$ |
| $10^{8}$ | forward, adjusted | 2.397 | 8.550 | 0.284 | `100staged` | 3, 9.99, 1 | 0.856 to 1.251 | 1.37 | yes | $1\cdot10^{-19}$ |  |
| $10^{8}$ | backward | 2.422 | 9.188 | 0.316 | `100` | 2.5, 9.99, 0.5 | 0.920 to 1.032 | 0.59 | yes | $1\cdot10^{-19}$ | $1.3\cdot10^{-19}$ |
| $10^{8}$ | backward | 2.422 | 9.188 | 0.316 | `100staged` | 3, 9.99, 1 | 0.920 to 1.238 | 1.18 | yes | $1\cdot10^{-19}$ |  |
| $10^{8}$ | backward, adjusted | 2.408 | 8.525 | 0.307 | `100` | 2.5, 9.99, 0.5 | 0.853 to 1.038 | 0.69 | yes | $1\cdot10^{-19}$ | $1.5\cdot10^{-19}$ |
| $10^{8}$ | backward, adjusted | 2.408 | 8.525 | 0.307 | `100staged` | 3, 9.99, 1 | 0.853 to 1.246 | 1.37 | yes | $1\cdot10^{-19}$ |  |
| $10^{9}$ | forward | 3.296 | 7.052 | 0.622 | `1000` | 2.5, 9.99, 0.5 | 0.706 to 0.758 | 1.00 | yes | $1\cdot10^{-21}$ | $1.2\cdot10^{-21}$ |
| $10^{9}$ | forward | 3.296 | 7.052 | 0.622 | `1000staged` | 3, 9.99, 1 | 0.706 to 0.910 | 2.01 | yes | $1\cdot10^{-21}$ |  |
| $10^{9}$ | forward | 3.296 | 7.052 | 0.622 | `broad` | 6, 11, 3 | 0.641 to 1.820 | 7.30 | yes | $2\cdot10^{-22}$ | $1.0\cdot10^{-21}$ |
| $10^{9}$ | forward, adjusted | 3.290 | 6.579 | 0.633 | `1000` | 2.5, 9.99, 0.5 | 0.659 to 0.760 | 1.15 | yes | $1\cdot10^{-21}$ | $1.3\cdot10^{-21}$ |
| $10^{9}$ | forward, adjusted | 3.290 | 6.579 | 0.633 | `1000staged` | 3, 9.99, 1 | 0.659 to 0.912 | 2.31 | yes | $1\cdot10^{-21}$ |  |
| $10^{9}$ | forward, adjusted | 3.290 | 6.579 | 0.633 | `broad` | 6, 11, 3 | 0.598 to 1.824 | 8.39 | yes | $2\cdot10^{-22}$ | $1.1\cdot10^{-21}$ |
| $10^{9}$ | backward | 3.303 | 6.706 | 0.547 | `1000` | 2.5, 9.99, 0.5 | 0.671 to 0.757 | 1.11 | yes | $1\cdot10^{-21}$ | $1.3\cdot10^{-21}$ |
| $10^{9}$ | backward | 3.303 | 6.706 | 0.547 | `1000staged` | 3, 9.99, 1 | 0.671 to 0.908 | 2.22 | yes | $1\cdot10^{-21}$ |  |
| $10^{9}$ | backward | 3.303 | 6.706 | 0.547 | `broad` | 6, 11, 3 | 0.610 to 1.816 | 8.07 | yes | $2\cdot10^{-22}$ | $1.1\cdot10^{-21}$ |
| $10^{9}$ | backward, adjusted | 3.316 | 6.520 | 0.526 | `1000` | 2.5, 9.99, 0.5 | 0.653 to 0.754 | 1.17 | yes | $1\cdot10^{-21}$ | $1.4\cdot10^{-21}$ |
| $10^{9}$ | backward, adjusted | 3.316 | 6.520 | 0.526 | `1000staged` | 3, 9.99, 1 | 0.653 to 0.905 | 2.35 | yes | $1\cdot10^{-21}$ |  |
| $10^{9}$ | backward, adjusted | 3.316 | 6.520 | 0.526 | `broad` | 6, 11, 3 | 0.593 to 1.810 | 8.54 | yes | $2\cdot10^{-22}$ | $1.2\cdot10^{-21}$ |

**The designs for $10^7$ and $10^8$ years are met as the bases stand, in both directions.** At $10^8$ years the product $BC/T$ is 21.9 forward and 22.3 backward at every step, below the 24.975 that the tight designs need. The basis stored with the gap monitor exceeds that number on two saved matrices. Against the tight caps the frame is 3% to 16% below, the inverse 8% to 15% and the curvature 7% to 44%. The staged caps leave 19% to 30% on the frame and a factor of 2.1 to 3.6 on the curvature. The scale window shows how far a common factor can trade these margins.

**At $10^9$ years the frame exceeds 2.5 and 3, and a scalar factor repairs it.** The product $BC/T$ is 23.2 forward and 22.2 backward, below the 29.97 that `1000staged` needs and the 24.975 that `1000` needs.

- **`1000staged`**: any factor between 0.71 and 0.91 brings the frame under 3 and the inverse under $9.99\,T$ in both directions. The cap on the curvature then reads $H\le1/s^2$ in the unscaled frame, between 1.2 and 2.0.
- **`1000`**: the factor lies between 0.71 and 0.76, and the curvature allowed is between 0.87 and 1.0.
- **`broad`** leaves a factor of 1.5 on the inverse and 1.8 on the frame, and allows $H$ up to 7.3.
- **With the adjusted bases** the product is 21.6 in both directions at the larger of the two step sizes. The factor for `1000staged` lies between 0.66 and 0.90 and the curvature allowed between 1.2 and 2.3. For `1000` the factor is 0.66 to 0.75 and the curvature allowed 0.88 to 1.15. The measured curvature is 0.63 and 0.53.
- **The choice of SJSU HQ.** For its [short Lean test](../../applications/sjsu/native/checkpoints/basis/billion/README.md#why-the-staged-design) of `1000staged` it scaled the unadjusted bases by $55/64$, with a guard of 15% on the inverse. That scale allows a curvature of about 1.35 in the unscaled frame.

**Over $10^9$ years one chart gives $H=0.62$ forward and 0.55 backward at every step.** The first pass carried the charts of $10^8$ years, rewritten in the billion-year frames, over the whole run. Without a new fit $H$ grew steadily, to 8.4 forward and 5.5 backward at every step. The tensor fitted on the 20,001 samples of that pass brings the sampled value to 0.582 and 0.510. Least squares alone gives 0.706 and 0.512. The second pass, in 40 pieces, measured the fitted chart at every step: **0.622 forward and 0.547 backward**, 7% above the samples in both directions. The forward maximum lies in the first 2.4 million years and the backward one near 996 million years. The ratio $H/B^2$ is 0.057 and 0.050, as at $10^8$ years.

For the adjusted bases `refit.py` fits 0.593 and 0.491 on the same samples. The table gives the sampled values for all four bases.

| Direction | Basis | Sampled $H$ before the fit | Sampled $H$ of the fitted chart | Largest at year | By tenths of the run |
|---|---|---:|---:|---:|---|
| forward | as fitted | 8.31 | **0.582** | 600,000 | 0.58 0.54 0.53 0.51 0.54 0.56 0.55 0.56 0.55 0.56 |
| forward | adjusted | 8.48 | **0.593** | 600,000 | 0.59 0.55 0.53 0.52 0.56 0.57 0.56 0.57 0.55 0.57 |
| backward | as fitted | 5.21 | **0.510** | −972,700,000 | 0.40 0.35 0.30 0.25 0.27 0.30 0.32 0.35 0.42 0.51 |
| backward | adjusted | 5.17 | **0.491** | −972,700,000 | 0.40 0.34 0.30 0.25 0.22 0.24 0.28 0.34 0.41 0.49 |

**At every step the adjusted bases give 0.633 and 0.526**, 7% above these sampled values. For the bases as fitted the pass at every step also found 7% more than the samples. The sampled values are in `results/refit_fwd_1e9.json` and `results/refit_bwd_1e9.json`.

**The bases as fitted meet `1000`, `1000staged` and `broad` at every step.** The tightest limit is the 1.00 that `1000` allows the forward basis, against the measured 0.62. With the measured norms plus 2%, the scalar test of `1000` admits a radius of $1.2\cdot10^{-21}$ forward and $1.3\cdot10^{-21}$ backward, against its design radius of $10^{-21}$. The scale $55/64$ of SJSU HQ turns the measured 0.62 and 0.55 into 0.46 and 0.40, against the cap of 1 of `1000staged`. The adjusted bases meet the three designs too. Their tightest limit is 1.15 forward, against the measured 0.63, and their radii in the same test are $1.3\cdot10^{-21}$ and $1.4\cdot10^{-21}$.

**The design radii are close to what these bases allow.** For the tight designs the last column replaces the caps by the measured norms plus 2% and asks the same scalar test for the largest radius. It gives $1.7\cdot10^{-17}$ and $1.6\cdot10^{-17}$ at $10^7$ years and $1.3\cdot10^{-19}$ at $10^8$, against design radii of $10^{-17}$ and $10^{-19}$.

### What the largest radius depends on

With `--sensitivity`, `designs.py` raises and lowers each measured norm by 5% and reports the change of the logarithm of the largest radius per unit of the logarithm of that norm. This is done for the designs with a single scalar test.

| Years | Direction | Design | Largest radius | Response to $B$ | to $C$ | to $H$ |
|---|---|---|---:|---:|---:|---:|
| $10^{7}$ | forward | `10` | $1.75\cdot10^{-17}$ | −1.25 | −1.57 | −0.12 |
| $10^{7}$ | backward | `10` | $1.57\cdot10^{-17}$ | −1.16 | −1.60 | −0.19 |
| $10^{8}$ | forward | `100` | $1.34\cdot10^{-19}$ | −1.29 | −1.56 | −0.10 |
| $10^{8}$ | forward, adjusted | `100` | $1.49\cdot10^{-19}$ | −1.29 | −1.56 | −0.10 |
| $10^{8}$ | backward | `100` | $1.29\cdot10^{-19}$ | −1.27 | −1.57 | −0.12 |
| $10^{8}$ | backward, adjusted | `100` | $1.47\cdot10^{-19}$ | −1.28 | −1.56 | −0.11 |
| $10^{9}$ | forward | `1000` | $1.19\cdot10^{-21}$ | −1.27 | −1.59 | −0.13 |
| $10^{9}$ | forward | `broad` | $1.02\cdot10^{-21}$ | −1.07 | −1.66 | −0.12 |
| $10^{9}$ | forward, adjusted | `1000` | $1.32\cdot10^{-21}$ | −1.27 | −1.59 | −0.12 |
| $10^{9}$ | forward, adjusted | `broad` | $1.15\cdot10^{-21}$ | −1.08 | −1.65 | −0.12 |
| $10^{9}$ | backward | `1000` | $1.30\cdot10^{-21}$ | −1.29 | −1.58 | −0.11 |
| $10^{9}$ | backward | `broad` | $1.13\cdot10^{-21}$ | −1.10 | −1.65 | −0.10 |
| $10^{9}$ | backward, adjusted | `1000` | $1.36\cdot10^{-21}$ | −1.30 | −1.58 | −0.10 |
| $10^{9}$ | backward, adjusted | `broad` | $1.18\cdot10^{-21}$ | −1.11 | −1.64 | −0.10 |

**The radius follows $B$ and $C$, and hardly $H$.** It falls roughly as $B^{1.3}C^{1.6}$. Halving $H$ at $10^9$ years forward would raise it by 7%. At the largest radius of that row, 84% of the growth budget of [budget.py](../../applications/sjsu/native/quadratic/budget.py) goes to the cubic term of the residual, which is proportional to $T\,C\,B^3$ and to the cube of the radius cap. $H$ enters through the contraction rate, which is 0.12 there, and through the entry test. So a lower $BC$ enlarges the radius. A lower $H$ adds room under its cap and little else. This is why the adjusted column lengths raise the radius by 11% and 14% at $10^8$ years, and by 11% and 5% at $10^9$, with nearly the same $H$.

**Other column directions lower $H$ but not $BC$.** [directions.py](../../applications/sjsu/conditioning/directions.py) replaces the frame $F(t)$ by $F(t)M$ for a matrix $M$ near the identity. On the 20,001 samples of the first billion-year pass it lowers the sum of $\log B$, $\log C$ and $\log H$, weighted with the responses of design `1000`, over $M$ and the chart tensor together. The method is linear programming inside a trust region. It is run on all samples, and on every second sample with the others held out.

| Direction | Fitted on | $BC$ | $H$ | Estimated radius | $BC$ on the samples held out | $H$ there | Estimated radius there |
|---|---|---:|---:|---:|---:|---:|---:|
| forward | all | −5.2% | 0.582 to 0.434 | +13% | | | |
| forward | even samples | −6.2% | 0.582 to 0.429 | +16% | +0.4% | 0.578 to 0.483 | +3.1% |
| forward | odd samples | −6.4% | 0.578 to 0.425 | +15% | +0.8% | 0.582 to 0.444 | +2.5% |
| backward | all | −7.4% | 0.510 to 0.450 | +14% | | | |
| backward | even samples | −9.9% | 0.510 to 0.408 | +20% | −2.1% | 0.509 to 0.433 | +5.1% |
| backward | odd samples | −8.1% | 0.509 to 0.431 | +16% | 0.0% | 0.510 to 0.435 | +2.1% |

**On the samples held out, $BC$ does not fall.** The fitted matrices lower the sampled $BC$ by 5% to 10% at the dates they were fitted on and by 2% at most elsewhere. So that gain follows the sampled dates and not the orbit. What survives is a lower $H$, by 15% to 24%, which is worth 2% to 5% of radius. The off-diagonal entries of $M$ stay below 0.1. **For the radius of the designs, the bases as fitted are as good as these samples can tell.** A design that needed a lower $H$ could have it at an unchanged $BC$. None of the changed frames was run at every step, and the estimated radii use the responses of the first table. The fits are in `results/directions_fwd_1e9.json` and `results/directions_bwd_1e9.json`.

**The column lengths could be adjusted because the runs record the maxima of every row over every step.** A row of the inverse scales exactly with the length of its column, so those maxima suffice. A change of direction mixes the rows, and its effect at the dates between the samples is not known from the stored maxima.

### Starting points for the driver

[export_pin.py](../../applications/sjsu/conditioning/export_pin.py) writes a frame and its chart as a `.pin` file: the epoch row of the checkpoint tables with the proposed frame at scale $2^{96}$, then the 936 chart entries. Its self-test rebuilds the two starting points of the driver's example from the driver's stored integers and obtains the recorded hashes. The files `results/chart_*.pin` hold the charts measured above. **They are proposals from binary64 experiments.** Only the Lean replay can accept them, and this machine has no Lean build to try even a short interval. SJSU HQ has since [tried them](../../applications/sjsu/native/checkpoints/basis/billion/README.md#what-lean-checked). The charts for $10^7$ and $10^8$ years passed the first 32 years each way under their designs. Carried to the scaled billion-year frames, the charts of $10^8$ years passed 125 years each way under `1000staged`. **`results/chart_fwd_1e9.pin` and `results/chart_bwd_1e9.pin` hold the billion-year frames with the charts fitted over the whole billion years**, the charts that the second pass measured at every step. For the scale of SJSU HQ, `reframe.py --scale 55 64` with the matching `axes_*_1e9.txt` and `export_pin.py --scale 55 64` write the same file, byte for byte.

## Correction passes over the whole run

**The Lean blocks need start states that join.** A block of 2,500 years starts from a stored state and frame, and its end must agree with the next stored start to within a fixed tolerance. For the design `1000` that is $2^{30}$ units of $2^{-160}$ for the state, $7.3\cdot10^{-40}$, and $2^{34}$ units of $2^{-96}$ for the frame, $2.2\cdot10^{-19}$. The pilot holds its state in 96-bit fixed point. The [correction passes](../../applications/sjsu/native/checkpoints/shooting.py) of SJSU HQ close the gap: each pass integrates every block from its stored start and moves all starts together.

[starts.py](../../applications/sjsu/conditioning/starts.py) makes the first table of starts from the records of a finished pilot. The states do not depend on the frame that the pilot carried, so the pilots of this note serve for any basis. [passrun.py](../../applications/sjsu/conditioning/passrun.py) runs a pass on any number of whole nodes of a cluster, through the code of `shooting.py`.

**With fixed derivatives the passes would probably not converge over $10^9$ years.** `shooting.py` uses the derivatives of its first pass in every later one. They belong to the uncorrected states. A run over $10^7$ years, 4,000 blocks forward, shows the cost. The table gives the largest gap at a join and the largest move of a start state in the first and last tenth of the run. The tools number the passes from 0.

| Pass | State gap, first tenth | last tenth | State move, first tenth | last tenth | Frame gap, last tenth |
|---:|---:|---:|---:|---:|---:|
| 1 | $6.6\cdot10^{-20}$ | $6.2\cdot10^{-20}$ | $3.6\cdot10^{-15}$ | $3.5\cdot10^{-13}$ | $5.6\cdot10^{-1}$ |
| 2 | $1.2\cdot10^{-26}$ | $1.1\cdot10^{-22}$ | $1.7\cdot10^{-27}$ | $1.6\cdot10^{-23}$ | $3.2\cdot10^{-10}$ |
| 3 | $1.0\cdot10^{-38}$ | $1.0\cdot10^{-32}$ | $1.6\cdot10^{-34}$ | $1.4\cdot10^{-26}$ | $1.0\cdot10^{-19}$ |
| 4 | $4.6\cdot10^{-43}$ | $9.1\cdot10^{-36}$ | $1.2\cdot10^{-39}$ | $9.7\cdot10^{-37}$ | $8.5\cdot10^{-23}$ |
| 5 | $5.1\cdot10^{-43}$ | $5.0\cdot10^{-43}$ | | | $1.0\cdot10^{-23}$ |

Every join fits after five passes, in both directions. From the second pass to the third the move shrinks by $9\cdot10^{-8}$ in the first tenth and by $9\cdot10^{-4}$ in the last. **That factor grows like the fourth power of the time from the epoch.** Continued, it reaches one near $6\cdot10^7$ years. This is an extrapolation from one run, and no longer run with fixed derivatives was tried.

**Renewed derivatives remove the obstacle at no extra cost.** `starts.py restart` writes a new correction directory from the corrected states, with the identity as every frame. Its first pass integrates the same blocks as the next ordinary pass would and computes the derivatives on the corrected states. Over $10^7$ years, with the derivatives renewed once after the first pass, the state gap falls from $1.1\cdot10^{-22}$ to $5\cdot10^{-42}$ in one pass, against $10^{-32}$ before. Every join fits after four passes instead of five, in both directions. The frame gap is then what remains: $4\cdot10^{-19}$ in the pass after the renewal, flat along the run and just above its tolerance, and $10^{-23}$ in the next.

**The first pass over $10^9$ years is complete in both directions**, 800,000 blocks. Its largest state gap is about $10^{20}$ tolerances, the same in every tenth of the run, as expected of a 96-bit pilot. The corrected starts differ from the pilot by at most this much in position, in units of $10^{-9}$ AU:

| Tenth of the run | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| forward | 0.041 | 0.165 | 0.368 | 0.658 | 1.03 | 1.49 | 2.02 | 2.64 | 3.36 | 4.13 |
| backward | 0.041 | 0.165 | 0.371 | 0.659 | 1.03 | 1.47 | 2.01 | 2.64 | 3.34 | 4.13 |

The correction grows like $t^2$. Over $10^7$ years it was $3.5\cdot10^{-13}$ AU, which predicts $3.5\cdot10^{-9}$. **The norms of this note should carry over to the corrected orbit.** The two programs above end 1 AU apart, and their block maxima still agree to about 1%. A displacement of $4\cdot10^{-9}$ AU is far smaller.

**The second pass, with renewed derivatives, is complete too.** Its largest state gap is $1.06\cdot10^{-14}$ forward and $1.07\cdot10^{-14}$ backward. The largest move of a start in position, in units of $10^{-15}$ AU:

| Tenth of the run | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| forward | 0.00017 | 0.0028 | 0.014 | 0.044 | 0.108 | 0.225 | 0.417 | 0.717 | 1.17 | 1.81 |
| backward | 0.00017 | 0.0028 | 0.014 | 0.044 | 0.109 | 0.223 | 0.417 | 0.718 | 1.16 | 1.81 |

This move grows like $t^4$, as the square of the first one should. Scaling the run over $10^7$ years had predicted a gap of $1.1\cdot10^{-14}$ and a move of $1.6\cdot10^{-15}$ AU.

**The third pass is complete. Its gap was as predicted, its move was not.** The derivatives were renewed again before it. The largest state gap is $2.02\cdot10^{-27}$ forward and $2.04\cdot10^{-27}$ backward. The first two passes give a gap of 627 times the square of the move before it, which predicts $2.1\cdot10^{-27}$. An earlier version of this note scaled the move in the same way and expected $5\cdot10^{-28}$ AU. The largest move of a start in position, in AU, is far larger late in the run:

| Tenth of the run | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| forward | $6.6\cdot10^{-27}$ | $7.4\cdot10^{-24}$ | $4.3\cdot10^{-22}$ | $7.7\cdot10^{-21}$ | $7.2\cdot10^{-20}$ |
| backward | $6.7\cdot10^{-27}$ | $7.3\cdot10^{-24}$ | $4.3\cdot10^{-22}$ | $7.7\cdot10^{-21}$ | $7.2\cdot10^{-20}$ |

| Tenth of the run | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|
| forward | $4.5\cdot10^{-19}$ | $2.1\cdot10^{-18}$ | $7.9\cdot10^{-18}$ | $2.6\cdot10^{-17}$ | $7.4\cdot10^{-17}$ |
| backward | $4.4\cdot10^{-19}$ | $2.1\cdot10^{-18}$ | $7.9\cdot10^{-18}$ | $2.6\cdot10^{-17}$ | $7.4\cdot10^{-17}$ |

This move grows like $t^{10}$. A likely reason, not tested separately: a small part of each gap is not undone at the next join and adds up along the orbit. The gaps grow like the square of the second move, $t^8$, and a constant push along the orbit adds a factor $t^2$. The first move is almost a solution of the linear equation, a slow drift along the orbit, so its square left no such part. The second move is not of that kind. By that reasoning the fourth move should have been small again. It was not, as shown next, so this explanation is at best incomplete.

**The fourth pass is complete. Again its gap was as predicted and its move was not.** It kept the derivatives of the third. The largest state gap is $3.35\cdot10^{-30}$ forward and $3.41\cdot10^{-30}$ backward, where the factor 627 predicts $3.4\cdot10^{-30}$. In the first three tenths the state gaps are inside their tolerance. The frame gaps are about twice their tolerance there, as in the shorter run, and $1.1\cdot10^{-13}$ at the end. An earlier version of this note expected a move of $6\cdot10^{-31}$ AU, by the pattern of the second pass. The largest move in position, in AU, from every 25th start and the last 200, is up to 3,000 times that:

| Tenth of the run | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| forward | $9.4\cdot10^{-37}$ | $8.0\cdot10^{-36}$ | $9.4\cdot10^{-34}$ | $3.1\cdot10^{-32}$ | $4.5\cdot10^{-31}$ |
| backward | $3.6\cdot10^{-36}$ | $8.4\cdot10^{-36}$ | $9.0\cdot10^{-34}$ | $3.1\cdot10^{-32}$ | $4.3\cdot10^{-31}$ |

| Tenth of the run | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|
| forward | $4.0\cdot10^{-30}$ | $2.4\cdot10^{-29}$ | $1.3\cdot10^{-28}$ | $5.3\cdot10^{-28}$ | $1.8\cdot10^{-27}$ |
| backward | $3.9\cdot10^{-30}$ | $2.5\cdot10^{-29}$ | $1.2\cdot10^{-28}$ | $5.0\cdot10^{-28}$ | $1.8\cdot10^{-27}$ |

The moves of these passes have now been forecast wrongly twice. The gaps have followed their formula every time, so only the gaps are forecast below.

**The fifth pass is complete, and every join fits in both directions.** It still used the derivatives of the third, taken before the third move. Its gap should then be about $2\cdot627$ times the product of the third and fourth moves. The largest state gap at a join, in units of its tolerance $7.3\cdot10^{-40}$:

| Tenth of the run | 1 to 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|
| forward | 0.0010 | 0.0012 | 0.0076 | 0.075 |
| backward | 0.0010 | 0.0011 | 0.0071 | 0.071 |
| formula | below 0.0001 | 0.0018 | 0.024 | 0.23 |

In the first seven tenths the gaps are at the rounding level of the integration. In the last two they are a third of the formula. The largest frame gap is $4.9\cdot10^{-23}$, a factor 4,400 inside its tolerance. The comparison of `shooting.py` covers all 399,999 joins in each direction. The [record of the tables](../../applications/sjsu/conditioning/results/tables_1e9.json) gives their digests. No sixth pass is needed.

Everything in this section is a proposal. A small gap says that the stored starts are consistent. Only the Lean replay of the blocks and of their joins can prove a bound.

### The proof jobs on whole nodes

**A rehearsal of the whole chain passed over 240,000 years each way.** It took the first 96 blocks per direction of the finished $10^7$-year table, which starts from the adjusted bases, at the settings of the design `1000` with `--method c --batched`. All 192 blocks were proved at the first attempt, then the 14 joins and the final statement `SJSUNative.Bound1000At960000`, and the audit accepted the 207 records. Its assumptions are the three standard axioms and the 192 compiled decisions. This is a small test of the procedure with these bases. It says nothing about later times.

**The whole run over $10^7$ years is proved in both directions.** It uses the complete table of that run, 4,000 blocks of 2,500 years per direction, at the settings of the design `1000`. All 8,000 blocks, the joins and the final statement `SJSUNative.Bound1000At40000000` are checked, 8,535 records in total. The audit of 24 December found none missing and none failed. The theorem gives confinement of the full planar system for $10^7$ years in each direction, for the exact Table 1 orbit and for every initial state in a physical box of half-width $10^{-31}$ around it. It also gives the no-crossing conclusion for that box. The six final `#print axioms` reports each list the three standard axioms and the 8,000 compiled decisions, and nothing else. The blocks and joins took 603 core-hours.

**What this does and does not show.** The trust is that of the [million-year certificate](../../applications/sjsu/native/recorded/README.md): every block relies on compiled Lean evaluation. The proof has not been rerun independently, and no kernel replay was made. The tables and proof files are not in the repository. The [receipt](../../applications/sjsu/conditioning/results/proof_1e7.json) gives their digests. The settings are those of the billion-year plan, so the chain from table to audit has now worked once on a complete run. It says nothing about times beyond $10^7$ years.

**Open files were the obstacle on a large node.** A Lean process that checks a block keeps about 6,000 library files mapped, and Linux counts each one as open. The nodes used here allow 131,072 for the whole machine, so about 22 processes fit on 96 cores, and further ones fail with "Too many open files in system". `cat /proc/sys/fs/file-max` shows the limit of a node. Raising it is the clean solution where the site agrees. Otherwise [fewmaps.c](../../applications/sjsu/conditioning/fewmaps.c) can be preloaded. It refuses to map files below a chosen size, and Lean then reads them into ordinary memory through its own fallback. With a limit of 400,000 bytes, 96 processes kept 37,000 files open. The library alters no data. Of the blocks, 22 were also proved without it, and the sources, compiled proofs, reports and proposal digests agreed byte for byte.

| 96 processes on a node with 96 cores (Intel Xeon Max 9468) | |
|---|---:|
| CPU time per block, generator and Lean | 289 s |
| Wall time for 192 blocks | 612 s |
| Memory in use, with the temporary files in memory | 320 GB |
| Largest memory in use, when all blocks end together | 349 GB |
| CPU time per join of 16 | 4.5 s |

At that rate the 800,000 blocks of $10^9$ years need about 710 node-hours, or 68,000 core-hours.

**Other nodes cost about the same per block.** Two to four full rounds of blocks on each of three kinds of node, with every process busy:

| Node | Processes | CPU time per block | Wall time per block | Blocks per hour | Core-hours for 800,000 blocks |
|---|---:|---:|---:|---:|---:|
| 96 cores, 384 GB (Intel Xeon Max 9468) | 96 | 286 s | 292 s | 1,180 | 65,000 |
| 96 cores, 256 GB (AMD Milan) | 70 | 228 s | 234 s | 1,080 | 71,000 |
| 40 cores, 192 GB | 40 | 304 s | 313 s | 460 | 69,000 |

Memory allows only 70 processes on the second kind, and each of them is faster in return. These costs leave out the time lost at the end of a job, when a block no longer fits. By estimate that is a fifth to a third with 30-minute jobs and less than a tenth with two-hour jobs. Limits of 200,000 and 400,000 bytes for `fewmaps.c` gave the same speed. The lower one keeps 53,000 instead of 28,000 files open with 70 processes and saves 7 GB.

**The proof of $10^9$ years is running.** The plan was prepared on 25 December from the tables of the fifth pass, with the settings and the engine of the $10^7$-year proof. It has 800,000 blocks. The first 734 were proved at the first attempt, in 279 s of CPU time on average. `proofrun.py --chunk` takes the blocks outward from the epoch in groups of 80,000, so the first $10^8$ years in each direction are complete first.

**Finished blocks are now kept in one file per node.** On the afternoon of 25 December nine of the fifteen nodes in use stood still: each of their processes was waiting for the shared file system to create a folder for a finished block, and none came back. The finished blocks were not affected. Since then the processes of a node publish into node-local storage and append to one file ([packs.py](../../applications/sjsu/conditioning/packs.py)). The joins and the audit take the blocks from there and check them as before.

**The first $10^8$ years are proved in both directions.** They use the first 40,000 blocks per direction of the billion-year plan, joined as described in the next paragraph. All 80,000 blocks, the 5,336 joins and the final statement `SJSUNative.Bound1000At400000000` are checked, 85,337 records in total. The audit of 26 December found none missing and none failed. The theorem gives confinement of the full planar system for $10^8$ years in each direction, for the exact Table 1 orbit and for every initial state in a physical box of half-width $10^{-31}$ around it, and the no-crossing conclusion for that box. The six final `#print axioms` reports each list the three standard axioms and 80,000 compiled decisions, and nothing else. The cost was 6,681 core-hours, and the longest block took 588 s. The joins took 33 minutes and the audit 4 minutes on one node with 96 cores. The [receipt](../../applications/sjsu/conditioning/results/proof_1e8.json) gives the digests. The limits stated above for $10^7$ years hold here as well: the proof relies on compiled evaluation, it has not been rerun independently, and the tables and proof files are not in the repository.

**A shorter duration can be joined on its own.** The Lean source of a block names its two end states and its dates, not the duration of the run. [shorter.py](../../applications/sjsu/conditioning/shorter.py) writes the plan of a shorter run from the first rows of the same tables and copies the finished blocks there. Each copy is checked against the source that the shorter plan asks for. The joins and the audit are the usual ones. As a test, the first 400 blocks per direction of the $10^7$-year proof gave `SJSUNative.Bound1000At4000000`, one million years, and the audit accepted its 857 records.

## Limits of these experiments

- **Arithmetic.** Binary64 throughout. The defect of $F^{-1}F-I$ grows like $T^{3/2}$: $3\cdot10^{-7}$ at $10^6$ years, $10^{-5}$ at $10^7$, $3\cdot10^{-4}$ at $10^8$ and $10^{-2}$ at $10^9$. At that rate it would be of order one before $10^{10}$ years. At $10^9$ years it already limits the inverse late in the run to about 1%, in this program and in the Taylor pilot. The state of the symplectic program loses energy at a constant rate, $4\cdot10^{-10}$ of it in $10^9$ years, and ends about 1 AU from the Taylor pilot along the orbits. The ten-billion-year target needs compensated or extended arithmetic in the tangent map of any pilot that stores the frame in binary64.
- **Vertices.** The bases were tested at half-year vertices, and at quarter-year vertices where a quarter-year row is shown. On the Taylor pilot the fitted billion-year bases were tested at every quarter-year vertex of the whole run. The frame norm of the adjusted bases was tested there on the blocks listed only. The charts were measured at half-year vertices of the symplectic flow only: the gap monitor carries no chart. The Lean tests work at quarter-year vertices, and the second-variation residual must hold at all real times.
- **The inverse.** $C$ here is the row sum of the exact inverse transported by the symplectic form. On the Taylor pilot it is the direct inverse of the pilot's frame. The Lean test bounds a proposed inverse and checks that it is close to an inverse.
- **Not the same trajectory.** The designs require the frame and the chart on the trajectory that the checker follows. A separate pilot can only suggest starting values.
- **Scope.** Planar Table 1 orbit only.

## Proposed next work

1. **Finish the Lean proof of the whole run.** The first $10^8$ years are proved. The section above gives the state of that work.
2. **Try the charts fitted over the whole billion years in the Lean trial of `1000staged`**, which so far uses the charts of $10^8$ years.
3. **Fit the chart by its largest row sum** in the parallel driver, or test the least-squares chart against the cap before a long run. At $10^9$ years forward least squares gives 0.71 where 0.58 is reachable.
4. **Improve the arithmetic.** Compensated sums for the state of the symplectic program would remove its loss of energy. A frame in extended precision is needed for an inverse better than 1% at $10^9$ years, and for any basis at $10^{10}$.
5. **A fit of the column directions for $BC$ needs denser data.** At every step $BC/T$ is 21% above its sampled value forward and 16% backward. The adjusted column lengths lowered it by 7% and 2.5%. A fit on one sample per 50,000 years follows the sampled dates. The frame near the dates of the peaks, or a far denser sampling, would be needed to gain more.
