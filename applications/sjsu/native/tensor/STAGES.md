# Staged bounds for the quadratic proof

One can allow a larger frame and twice as much curvature at one billion years by charging errors at the radius needed during each part of the proof. The same calculation gives a target for ten billion years. **All four results below are conditional.** Lean proves the error inequalities and their implications. The long orbits, frames and quadratic corrections still have to pass the [numerical checker](README.md#what-lean-checks).

## Four schedules

$T$ is the duration in years **each way**. The physical radius is the half-width per coordinate at the epoch, in the planar model. The last column gives the largest fraction of the allowed increase in any one stage, rounded up to nine decimal places.

| `--design` | $T$ | Physical radius | Years per stage | Stages | Largest fraction |
|---|---:|---:|---:|---:|---:|
| [`10staged`](../../validated/SJSUFull/Stages/Ten.lean) | 10,000,000 | $10^{-17}$ | 1,250,000 | 8 | 0.925207361 |
| [`100staged`](../../validated/SJSUFull/Stages/Hundred.lean) | 100,000,000 | $10^{-19}$ | 12,500,000 | 8 | 0.928665102 |
| [`1000staged`](../../validated/SJSUFull/Stages/Billion.lean) | 1,000,000,000 | $10^{-21}$ | 125,000,000 | 8 | 0.980344333 |
| [`10000staged`](../../validated/SJSUFull/Stages/TenBillion.lean) | 10,000,000,000 | $10^{-24}$ | 1,000,000,000 | 10 | 0.980358050 |

The [limits](../../validated/SJSUFull/Stages/Plans.lean) allow a frame row sum $B\le3$ and a quadratic row sum $H\le1$. The inverse supplied at the vertices must have norm at most $9.99T$. Its residual must imply a true inverse norm at most $10T$. These use the full duration even in stage one. The state, first-variation and second-variation residual bounds are $3\cdot10^{-42}$, $8\cdot10^{-22}$ and $10^{-10}$. The chart join allowance is $10^{-11}$ times the square of the coordinate radius.

The [original tight designs](../quadratic/README.md#four-designs) require $B\le2.5$ and $H\le0.5$. At one billion years a necessary test for a scalar rescaling is now $B C_{\rm proposed}/T\le29.97$, up from 24.975. This test alone cannot establish that the tensor or the residuals fit. The [relaxation theorem](../../validated/SJSUFull/Stages/Relax.lean) lets Lean reuse a tight segment under the staged bounds at the same $T$. The driver keeps the runs separate.

## Where the gain comes from

At vertex $i$ we represent a nearby point by $x_i+F_i w+Z_i(w,w)$ with $\|w\|\le r_i$. The [cost of one step](../../validated/SJSUFull/LongQuadratic/Plan.lean) grows with the radius used to bound it. In particular it contains cubic terms. Using a single final upper radius from the start overcharges the early steps.

For each stage, use its own upper radius $R$ to pay for every step through the end of that stage. [Finish](../../validated/SJSUFull/Stages/Window.lean) enlarges the last enclosure to exactly $R$ if any allowance is left. [Append](../../validated/SJSUFull/Stages/Append.lean) takes this very same $R$ as the next starting radius. It also checks that the larger join allowance still occurs only every 10,000 quarters. **No error is reset.** The state, frame and quadratic chart at every shared endpoint have to agree.

At $10^{10}$ years, even two terms alone rule out one constant upper radius with these tolerances. Write $C=10T$ and $D=8\cdot10^{-22}$. The first-variation residual and the extra frame allowance at block boundaries charge the following multiple of that upper radius before contraction losses.

$$
4T C\,\frac4{15}D+\frac{4T}{10000} C\,\frac{12}{2^{62}}
=0.85333\ldots+1.04083\ldots>1.
$$

With ten stages, $10^6 T r$ goes from 1,052 to 19,100. The largest fraction in the table includes the other terms and the contraction loss. This calculation changes the scalar estimates. The integer test still runs on **every** quarter year. No numerical speedup is assumed.

## Checking the calculations

From `applications/sjsu/native` run the following. The last line uses illustrative row norms. The middle argument of `--measured` is the proposed inverse norm **divided by $T$**.

```sh
python3 -I quadratic/test.py
python3 -I quadratic/stages.py
python3 -I quadratic/stages.py --design 1000staged --detail --measured 2.8 9.5 0.85
```

The [calculator](../quadratic/stages.py) uses fractions for the inequalities. The [Lean proof](../../validated/SJSUFull/Stages/Result.lean) checks them independently. Its conclusion uses the number of quarter years actually verified in both directions. For example, a pair of 500-quarter pieces starting at the epoch gives 125 years each way even with `--design 10000staged`.

For the numerical work follow [the short tests](README.md#further-checks) or the [cluster instructions](CLUSTER.md#preparing-a-larger-run). A scalar stage can span many jobs. The proof does not require the job boundaries to coincide with the stage boundaries. A full ten-billion-year run at 500 quarters per decision would require **160 million** compiled decisions. Test the sustained rate, storage, joins, and final import on the intended machines before allocating such a run.
