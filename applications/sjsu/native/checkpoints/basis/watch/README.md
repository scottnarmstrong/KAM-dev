# Finding peaks between saved samples

The [basis example](../README.md) had $BC/T=19.59$ over 4,001 samples of a forward, 100-million-year pilot. Here $B$ and $C$ denote the largest absolute row sums of a moving frame and its inverse, maximized separately. We restarted the same Taylor pilot inside **13 selected gaps** and inspected every quarter-year vertex in each gap. That covers 325,000 of the 100 million years, or **0.325%**. The first and last states, frames and rounding carries matched their saved records byte for byte.

Two stored matrices suffice to rule out uniform scaling for one proposed test. At one vertex $B$ reaches at least 2.53377635. At another $C/T$ reaches at least 9.88522769. Their product exceeds **25.04695**, above the **24.975** allowed by the [tight quadratic design](../../../tensor/README.md). The [test](../../test_watch.py) computes these two norms by exact rational arithmetic on the saved [first](B.txt) and [second](C.txt) records. A single scale multiplies one norm and divides the other by the same factor. The product cannot improve. This obstruction concerns the stored numerical matrices alone.

## A change of column lengths

We used seven gaps for the adjustment and six more to test it. Three endpoints belong to both sets because each gap includes its two endpoints. The first set includes the first and last gaps, the neighbors of the sampled maxima and one other late gap. The second includes three interior intervals and three additional late intervals. The selection deliberately emphasizes difficult dates. The original matrix was already fitted on an earlier run over the same horizon.

| Intervals | Basis | $B$ | $C/T$ | $BC/T$ |
|---|---|---:|---:|---:|
| Seven used for the adjustment | Original | 2.49669 | 9.88523 | 24.6803 |
| Same seven | Adjusted | 2.21011 | 9.60000 | 21.2171 |
| Six left out | Original | 2.53378 | 9.84457 | 24.9439 |
| Same six | Adjusted | 2.24281 | 9.64647 | 21.6352 |

The product across the union uses the largest $B$ and the largest $C$ even when they occur in different sets. It fell from **25.0470 to 21.6352**. The latter is about 13% below the design limit. The largest original inverse norm was about 23.5% above the earlier sampled maximum.

Write $Y$ for the frame. In each gap store one maximum $U_j$ for each of the 12 rows of $Y^{-1}$ and merge by taking componentwise maxima. Scaling column $j$ of $Y$ by $s_j>0$ divides row $j$ of the inverse by $s_j$. To make every recorded inverse row at most $c$, the smallest possible factors are $s_j=U_j/c$. Increasing a factor can only increase or preserve each frame row sum. This is the diagonal adjustment in [the original fit](../../balance.py), applied to collections of much finer samples.

For this test we used $c=960{,}000{,}000$ and replaced each $U_j$ by $\max(U_j,800{,}247{,}164)$ before dividing. The floor retains the previous 4,001-sample maximum rounded up to an integer. The [new proposal](direct.txt) is rounded to multiples of $2^{-60}$. After rounding, recompute the norms. Even the seven fitting intervals slightly exceeded the requested inverse target by about 0.5 in 960 million. The separate design cap for the inverse at this horizon is 999 million.

## Direct inversion and the skew form

The [monitor](../../watch.cpp) compares pivoted elimination with a faster inverse estimate. Write $D=Y(0)$ and let $\Omega$ denote the constant skew form in heliocentric position and relative velocity variables. With planet-to-Sun mass ratios $m$, the upper right block is

$$
M=\left(\operatorname{diag}(m)-\frac{mm^\top}{1+\sum_i m_i}\right)\otimes I_2.
$$

The lower left block is $-M$. Exact variational transport preserves $Y^\top\Omega Y=D^\top\Omega D$. This suggests the estimate

$$
G=(D^\top\Omega D)^{-1}Y^\top\Omega.
$$

The [driver](../../watch.py) checks the initial form and its inverse by rational arithmetic on the stored inputs. The Taylor pilot itself uses mixed precision. We used 64-bit significands for the matrix diagnostics. Across these 13 gaps the largest relative difference in the two inverse norms was $7.42\cdot10^{-4}$. The relative row norm of the matrix difference peaked at $9.44\cdot10^{-4}$. Although $G$ tracked the norm closely, $\|GY-I\|_\infty$ reached 0.01184. Direct inversion gave at most $1.34\cdot10^{-10}$ in the same numerical test. Use $G$ to locate candidate peaks. Keep the rigorous inverse and residual checks in the proof.

| Method | CPU seconds over three gaps | Projection in CPU hours for one pass over a billion years each way |
|---|---:|---:|
| Advance the pilot only | 7.360 | 54.5 |
| Pilot and direct inverse | 11.723 | 86.8 |
| Pilot and skew form | 9.234 | 68.4 |

Each method covered the same 75,000 years, in gaps 0, 3988 and 3999. We rotated the order of the methods. The times cover the C++ loop, excluding compilation, loading, emitting records and the final rational checks. The form reduced total time by **21.2%** in this comparison. The projected saving of about 18 CPU-hours applies to a pilot pass with these settings. The [Lean proof budget](../../../bench/README.md) is separate. Neither an exact calculation on saved samples nor agreement between floating-point methods establishes an orbit bound.

## Reproduce the comparison

From `applications/sjsu/native`, inspect the [records](observed.json) and the two exact samples with Python 3.10 or later. Add `--small` for a fresh two-year test in both directions. Add `--replay` to repeat all 26 interval comparisons. Both options need the C++20 compiler described in the [checkpoint guide](../../README.md). We used the default quarter-year pilot settings. The saved endpoints require compatible floating-point arithmetic.

```sh
python3 -I checkpoints/test_watch.py
python3 -I checkpoints/test_watch.py --small
python3 -I checkpoints/test_watch.py --replay
```

To reproduce the adjustment choose a new directory. Each job below can run independently. Use a separate directory for each time direction, input matrix and pilot.

```sh
set -e
w=$(mktemp -d)
b=checkpoints/basis
python3 -I checkpoints/watch.py build --out "$w/bin"
mkdir "$w/train"
for i in 0 3697 3876 3877 3987 3988 3999
do
    python3 -I checkpoints/watch.py job --build "$w/bin" --gap "$b/watch/$i.txt" \
        --years 25000 --axes "$b/forward.txt" > "$w/train/$i.json"
done
python3 -I checkpoints/rebalance.py --reports "$w/train" --axes "$b/forward.txt" \
    --cap 960000000 --floor 800247164 --out "$w/new.txt"
for i in 1823 2535 3100 3986 3989 3998
do
    python3 -I checkpoints/watch.py job --build "$w/bin" --gap "$b/watch/$i.txt" \
        --years 25000 --axes "$w/new.txt" --mode direct > "$w/check-$i.json"
done
```

Each gap file gives the side, start, end and original snapshot file digest followed by the epoch and two restart records. The separate `B.txt` and `C.txt` use **quarter-year indices** in the date field. To extract a different gap use `python3 -I checkpoints/watch.py select --snapshots "$snapshots" --index 0 --out "$w/gap.txt"` on an original `SJSU-PILOT` file. The index counts from zero. Set `--years` to the length of one gap. Default mode `both` compares the two inverses. For form-only screening choose `--mode form` and `--method form` in [the adjustment](../../rebalance.py).

When checking a whole set of reports, add `--through 100000000` to the adjustment to require contiguous coverage from zero to the intended date. This example deliberately fails that check. The report metadata can detect missing or inconsistent jobs. It cannot certify the pilot. Any chosen matrix still needs both directions, [checkpoint corrections](../../README.md), bounds between mesh vertices and a complete Lean replay.
