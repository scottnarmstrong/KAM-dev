# Testing the billion-year bases

**Zohar’s two proposed bases pass the first 2,500 years in each direction in Lean.** A separate quadratic test covers the first 125 years each way with a larger initial box. Both start at the epoch of the unaveraged planar Sun–Jupiter–Saturn–Uranus model. A billion-year proof remains open.

The [six input files](https://github.com/zkomargo/KAM-dev/tree/cdec63e53f6e90e44a434437543660c256be6e2d/applications/sjsu/conditioning/results) come from [Zohar’s branch](https://github.com/zkomargo/KAM-dev/blob/cdec63e53f6e90e44a434437543660c256be6e2d/docs/explorations/sjsu-full-basis-and-curvature.md). His [follow-up](https://github.com/zkomargo/KAM-dev/blob/8d7e742c48778be2c751baebf54735cbfa4c5347/docs/explorations/sjsu-full-basis-and-curvature.md) measures the moving frame and inverse over a billion years with both half-year and quarter-year steps. The six files have identical hashes at both revisions.

## What Lean checked

| Initial data | Design duration | Physical half-width | Proved time from the epoch |
|---|---:|---:|---:|
| Original forward and backward bases, linear test | 1 billion years | $10^{-31}$ | **±2,500 years** |
| Supplied quadratic charts | 10 million years | $10^{-17}$ | **±32 years** |
| Supplied quadratic charts | 100 million years | $10^{-19}$ | **±32 years** |
| Rescaled billion-year bases with transformed 100-million-year charts | 1 billion years, staged | $10^{-21}$ | **±125 years** |

For example, the first row checks two of the 800,000 blocks required by the linear billion-year plan. The design duration selects tolerances. The number of checked quarter years sets the theorem’s time interval. Each row has a separate pair of numerical proofs and a join. Each of the six conclusions for a row uses `propext`, `Classical.choice`, `Quot.sound` and two `native_decide` assumptions, one per direction. The [native tier](../../../README.md) trusts the Lean and C compilers and runtime arithmetic. The Rust/C and C++ programs propose data. Lean checks the interval residuals and endpoints. The [trial record](trial.json) gives the input digests, names of the compiled decisions, assumption report digests and timings. We regenerated the numerical proposals during the audits.

## What the Taylor data say

Write $B$ and $C$ for the largest absolute row sums of the moving frame and its inverse, maximized separately. Here the denominator is always the **target** $T=10^9$ years. The linear design asks for $B\le6$ and a proposed inverse norm $C\le11T$. The product limit 66 helps assess uniform scaling. The proof checks both inequalities separately.

| Taylor data with the original billion-year bases | Dates sampled | $B$ | $C/T$ | $BC/T$ |
|---|---:|---:|---:|---:|
| Forward through 100 million years | 4,001 | 3.23693 | 6.32915 | 20.4870 |
| Forward through 387 million years | 19,081 | 3.23692 | 6.32915 | 20.4870 |
| Backward through 10 million years | 4,001 | 3.26965 | 6.60137 | 21.5842 |

These are rational calculations on stored numerical matrices. The two forward archives used different initial frames. We applied the corresponding change of basis to each. In the first file the spacing is 25,000 years. In the second it is 2,500 years through 10 million years, then 25,000. The backward file has 2,500-year spacing and contains binary64 matrices without carries. The forward data include rounding carries. [The record](trial.json) identifies the large archives by digest. They are outside Git.

The 100-million-year file gives `BC_over_T` about 204.87 because that field divides by the sample duration. The inspector also reports `target.BC_over_target` about 20.49. The guard of 1.15 raises $C/T$ to 7.279 in the scaling test. The additional 287 million years of sparse samples never reach the late peak around 983 million years reported in Zohar’s forward experiment.

## Direct checks near the predicted peaks

We restarted the Taylor pilot at selected dates and evaluated the inverse directly at every quarter year. These intervals were chosen using the symplectic experiment. The agreement tests the method at those dates. Other peaks can occur elsewhere.

| Quantity | Taylor pilot, selected intervals | Zohar’s quarter-year run, full horizon | Difference |
|---|---:|---:|---:|
| Forward $B$ | 3.29652557 | 3.29649492 | 9.30 ppm |
| Backward $B$ | 3.30344372 | 3.30344165 | 0.63 ppm |
| Backward $C/T$ | 6.70556353 | 6.70554297 | 3.07 ppm |

Here ppm means parts per million relative to Zohar’s [forward](https://github.com/zkomargo/KAM-dev/blob/8d7e742c48778be2c751baebf54735cbfa4c5347/applications/sjsu/conditioning/results/basis_fwd_1e9.json) and [backward](https://github.com/zkomargo/KAM-dev/blob/8d7e742c48778be2c751baebf54735cbfa4c5347/applications/sjsu/conditioning/results/basis_bwd_1e9.json) results. His inverse comes from the symplectic form. The forward inverse peak near 983 million years lies outside our archive.

We started the backward probes from [saved higher precision checkpoints](backward.txt). The four windows cover 6.20–6.25, 6.35–6.40, 6.55–6.60 and 6.60–6.65 million years before the epoch. The largest $B$ was at −6,583,709.25 years and the largest $C$ at −6,203,736.75 years. At the ends of the windows, the difference from the stored state was below $10^{-16}$ per entry on this machine. For the original frame we compared the leading binary64 values, omitting the pilot’s rounding carries. They differed from the saved entries rounded to binary64 by less than $3\times10^{-10}$ per entry. These comparisons are numerical.

## Why the staged design

A restart of the Taylor pilot at year 12,725,000 gives $B=3.296526$ at year 12,727,669.25. Zohar’s quarter-year symplectic run gives 3.296495 for the whole interval. A second restart at year 12,950,000 gives $C/T=6.726913$ at year 12,950,316 by direct inversion. Both runs reproduced the saved endpoint 25,000 years later byte for byte.

The stored [frame witness](B.txt) and [inverse witness](C.txt) use quarter indices. Exact arithmetic on these two matrices gives $BC/T\ge22.17544$ on the tested data. The optional 15% inverse guard gives a lower bound of 25.50175. Uniformly scaling the columns by $s$ changes the two norms to $sB$ and $C/s$. With this guard, no common scale can meet the tight limits on these matrices, since $2.5\times9.99=24.975$. The guard tests sensitivity. It supplies no bound on numerical error and is optional in the proof design.

The [staged limits](../../../tensor/STAGES.md) allow $B=3$, $C/T=9.99$ and curvature $H=1$. Take the larger value of each norm over Zohar’s two step sizes, separately by direction. Including the same guard, the common scale interval is approximately $[0.812,0.908]$. We chose $s=55/64$. This predicts $sB\le2.839$ and $1.15C/(sT)\le9.438$ on those numerical runs. It would allow an unscaled curvature of about $1.354$.

For a starting chart we used the [exact coordinate change](../../../tensor/CLUSTER.md#keep-an-existing-initial-chart) from the supplied 100-million-year charts to the scaled billion-year frames. This is a starting guess. A fit at the shorter horizon can fail when continued. The billion-year curvature, interval residual bounds, checkpoint joins and full proof assembly are open.

## Timing

The two linear proof jobs took 148.62 and 145.45 CPU seconds with Rust/C proposals and the batched Lean check. The join took 4.38 seconds. At that rate 800,000 proof jobs would take about 32,675 CPU-hours. This comparison uses two jobs on a shared machine. It cannot attribute a speedup to the new bases. Keep the [matched-trial budget](../../../../../../docs/SJSU.md#current-cluster-estimates) for planning, with checkpoint preparation, joins, auditing and retries budgeted separately. The larger quadratic boxes require more work.

## Replay the comparisons

From `applications/sjsu/native` use a fresh absolute scratch directory `work` outside the checkout. The following commands fetch only the six proposed inputs. The first test checks the two saved witnesses by rational arithmetic. The second also builds the C++ gap monitor and replays two forward and four backward intervals from their saved starts.

```sh
set -eu
work=$(mktemp -d)
revision=cdec63e53f6e90e44a434437543660c256be6e2d
url="https://raw.githubusercontent.com/zkomargo/KAM-dev/$revision/applications/sjsu/conditioning/results"
z="$work/results"
mkdir "$z"
for direction in fwd bwd
do
    for name in "axes_${direction}_1e9.txt" "chart_${direction}_1e7.pin" "chart_${direction}_1e8.pin"
    do
        curl -fsSL "$url/$name" -o "$z/$name"
    done
done
python3 -I checkpoints/test_trial.py --results "$z"
python3 -I checkpoints/test_trial.py --results "$z" --replay
```

The [small example](../README.md#an-example-you-can-run) supplies 11 dates. If you have the full 4,001-date archive, set `snapshots` to its path instead. The last two commands just read the chosen file.

```sh
snapshots=checkpoints/basis/samples.txt
python3 -I checkpoints/axes.py inspect --side F --million-years 1000 \
    --axes "$z/axes_fwd_1e9.txt" --snapshots "$snapshots" --guard 1.15
python3 -I checkpoints/axes_exact.py --side F --million-years 1000 \
    --axes "$z/axes_fwd_1e9.txt" --snapshots "$snapshots"
```

## Replay the proofs

Follow the [build instructions](../../../tensor/README.md#replay-the-example) to create the Rust-enabled `$work/base` engine and `$work/quadratic` runtime. Keep `z` and `work` from the preceding example. Use fresh output directories to repeat the numerical proofs. The following runs require several CPU minutes each.

### Linear block

[The trial driver](../../trial.py) writes two proposed tables with the epoch and one endpoint each. It takes the initial state from Lean and uses the physical velocity convention in the axes files. The proof uses the batched checker.

```sh
tables="$work/linear-input"
run="$work/linear"
python3 -I checkpoints/trial.py --engine "$work/base" --out "$tables" \
    --forward "$z/axes_fwd_1e9.txt" --backward "$z/axes_bwd_1e9.txt" \
    --million-years 1000 --quarters 10000
python3 -I sjsu.py prepare --engine "$work/base" --out "$run" --million-years 1000 \
    --pieces 1 --method c --batched --forward "$tables/F.bin" --backward "$tables/B.bin"
for id in 0 1
do
    python3 -I sjsu.py job --out "$run" --stage 0 --id "$id"
done
python3 -I sjsu.py job --out "$run" --stage 1 --id 0
python3 -I sjsu.py audit --out "$run" --regenerate
```

### Original charts

The signed `.pin` files already encode the backward convention. This example uses the initial 128 quarter years under each design.

```sh
for k in 7 8
do
    design=10
    if [ "$k" = 8 ]; then design=100; fi
    run="$work/supplied-$k"
    for side in F B
    do
        label=fwd
        if [ "$side" = B ]; then label=bwd; fi
        python3 -I tensor/proof.py series --runtime "$work/quadratic" --out "$run" \
            --design "$design" --side "$side" --start 0 --end 128 --unit 128 \
            --input "$z/chart_${label}_1e$k.pin"
    done
    prefix="SJSUNative.Q$design"
    python3 -I tensor/proof.py join --runtime "$work/quadratic" --out "$run" \
        "${prefix}F0To128" "${prefix}B0To128"
    python3 -I tensor/proof.py audit --runtime "$work/quadratic" --out "$run" \
        "${prefix}both0To128" --regenerate
done
```

### Transformed charts

This example uses the [cluster driver](../../../tensor/CLUSTER.md) locally. The loop is specific to one 500-quarter piece per direction. The driver receives the transformed charts and both of their first-order tables.

```sh
for side in F B
do
    label=fwd
    if [ "$side" = B ]; then label=bwd; fi
    python3 -I tensor/reframe.py --input "$z/chart_${label}_1e8.pin" \
        --axes "$z/axes_${label}_1e9.txt" --side "$side" --scale 55 64 --out "$work/$side.pin"
done
tables="$work/staged-input"
run="$work/staged"
python3 -I checkpoints/trial.py --engine "$work/base" --pins --out "$tables" \
    --forward "$work/F.pin" --backward "$work/B.pin" --quarters 500
python3 -I tensor/parallel.py prepare --runtime "$work/quadratic" --out "$run" \
    --design 1000staged --span 500 --unit 500 \
    --forward "$tables/F.bin" --backward "$tables/B.bin" \
    --forward-pin "$work/F.pin" --backward-pin "$work/B.pin"
for stage in 0 1 2
do
    for id in 0 1
    do
        python3 -I tensor/parallel.py job --out "$run" --stage "$stage" --id "$id"
    done
done
python3 -I tensor/parallel.py job --out "$run" --stage 3 --id 0
python3 -I tensor/parallel.py audit --out "$run" --regenerate
```
