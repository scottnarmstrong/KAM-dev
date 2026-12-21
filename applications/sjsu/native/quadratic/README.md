# Can a quadratic chart enlarge the starting box?

[Lean proves four conditional results](../../validated/SJSUFull/LongQuadratic/Result.lean) for the full planar four-body system. The proof uses a moving frame $F$ and a quadratic correction $Z$. At each vertex a displacement has the form $Fw+Z(w,w)$. The correction absorbs the quadratic term in the equations of motion. At small radii the main remaining error is cubic. This changes which starting boxes might be feasible at long times.

**The numerical hypotheses are open.** These theorems do not establish that the required frame and chart exist along a billion-year orbit. The [quadratic driver](../tensor/README.md) checks both orders in short examples. To use these results over the target duration we must verify the [second-variation hypotheses](../../validated/SJSUFull/LongQuadratic/Evidence.lean) on the same trajectory, on all steps in both directions. A separate pilot, a small sampled curvature or a second computation on different polynomials will not suffice.

[Four additional schedules](../tensor/STAGES.md) carry the coordinate radius forward in stages. They allow larger frame and chart norms and give a target for ten billion years. The [staged calculator](stages.py) tests their scalar inequalities.

## Four designs

Let $T$ be the number of years in one direction. The bounds $B,C,H$ control the frame, its true inverse and the bilinear map $Z$ at every vertex. $H$ covers positions and velocities. For a symmetric array stored by upper triangle, count each off-diagonal term twice in the absolute row sum. The second-variation residual bound $L$ must hold at **all real times within each quarter year**. Each radius below is a half-width in every physical coordinate at the epoch, using AU and AU/year.

| Case | Years each way | Radius | $B$ | $C/T$ | $H$ | $L$ | Growth fraction, rounded up |
|---|---:|---:|---:|---:|---:|---:|---:|
| `10` | 10,000,000 | $10^{-17}$ | 2.5 | 10 | 0.5 | $10^{-8}$ | 0.840503878 |
| `100` | 100,000,000 | $10^{-19}$ | 2.5 | 10 | 0.5 | $10^{-9}$ | 0.843197079 |
| `1000` | 1,000,000,000 | $10^{-21}$ | 2.5 | 10 | 0.5 | $10^{-10}$ | 0.929660110 |
| `broad` | 1,000,000,000 | $2\cdot10^{-22}$ | 6 | 11.1 | 3 | $10^{-9}$ | 0.959962830 |

The first three [designs](../../validated/SJSUFull/LongQuadratic/Cases.lean) use the stricter Giga residuals even at ten million years. The **proposed** inverse norm is limited to $9.99T$. The residual test then bounds the **true** inverse by $10T$. The last case retains the [ordinary billion-year plan](../../validated/SJSUFull/Giga/Plans.lean) including its proposed inverse cap of $11T$. All four require state and first-variation residuals of at most $3\cdot10^{-42}$ and $8\cdot10^{-22}$. A chart join can use $10^{-11}$ times the square of the coordinate radius. The state and frame have extra join allowances only at block boundaries.

The [scalar comparison](../../validated/SJSUFull/LongQuadratic/Charges.lean) pays for these errors at every step. The growth fraction divides the required increase in coordinate radius by the available increase after allowing for the contraction that inverts the chart. The entry fraction describes the separate test at the epoch. Each must be at most one. For `1000` the entry fraction is about 0.9964, the contraction factor is 0.16 and the cubic term alone consumes 71.35% of the growth allowance. If only $L$ changes to $10^{-9}$ the growth fraction rises above 1.47. If only the first-variation residual changes to $10^{-20}$ the fraction rises above 1.27. Failure means that this particular sufficient test no longer works.

## Inspect the estimates

Run these commands from `applications/sjsu/native`. [The calculator](budget.py) uses rational arithmetic for the comparisons. Display percentages use floating point. The overrides explore the scalar test without proving any theorem or changing any checker.

```sh
python3 -I quadratic/test.py
python3 -I quadratic/budget.py --case 100
python3 -I quadratic/budget.py --case 1000
python3 -I quadratic/budget.py --case broad
python3 -I quadratic/budget.py --case 1000 --second 1e-9
python3 -I quadratic/budget.py --case 1000 --measured 2.45 9200000000 0.47
```

The last command uses illustrative $B,C,H$. Enter the absolute inverse norm, without dividing by the duration. If the columns of $F$ are multiplied by $s>0$ and $Z$ by $s^2$, the three bounds become $sB,C/s,s^2H$. The calculator tests whether an ideal scale can fit all three caps. A bound on $BC/T$ alone can miss an excessive $H$. Rounding, inverse residuals, the join errors and the differential residuals still need checking after rescaling.

Use [the validated application](../../validated/README.md#quadratic-charts-over-long-intervals) to check the Lean implications. The [first-order timings](../bench/README.md#packing-four-coefficients) exclude all additional work on the chart.
