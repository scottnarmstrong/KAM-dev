# How far can a frame difference be extrapolated?

For each shared date, let $A$ be the saved integer frame and $G$ the
rounded matrix from the numerical survey. Both are $54\times54$ matrices
on a grid of spacing $2^{-96}$. The measured difference is $A-G$.
The test asks whether **every** vector $x$ and scalar $|t|\le m$ satisfy

$$
L(t)=G+t(A-G), \qquad
\|L(t)x\|_\infty \le \|x\|_\infty
\le 600{,}000{,}000\,\|L(t)x\|_\infty.
$$

Here $t=0$ gives the survey frame and $t=1$ the integer frame.
The large multipliers below are deliberate stress tests. This is
one line in matrix space at each date. It does not bound the drift
of a future computation, or the motion between dates.

| Shared dates every 250 years | $m$ | What was checked |
|---|---:|---|
| 150,000 through 200,000, 201 pairs | 1,000 | [Lean estimates](../frames/statement.txt) and [inverse existence](../inverse/statement.txt) with seven compiled decisions |
| 150,000 through 250,000, 401 pairs | 375 | [Lean estimates](frames/statement.txt) and [inverse existence](inverse/statement.txt) with 13 compiled decisions |
| 247,000 and 250,000 | 1,000 | [Lean refutations](negative/statement.txt) of the upper bound on $\|x\|_\infty$ with one compiled decision |

The positive results give a usable encoded inverse even for the
additional perturbations of induced norm at most $10^{-10}$ specified
in the linked statements. The [existence proof](../../../formal/million/pilots/Inverse.lean)
does not guarantee that the generator will find the inverse. The two
experiments have separate module directories. Keep them separate
because both export the same theorem names with different $m$.

## When the cubic test fails

Write $D=m(A-G)$ and $u=t/m$. The
[checker](../../../formal/million/pilots/Sensitivity.lean) bounds the
coefficients of a cubic $P+uQ+u^2R+u^3S$ and of its left residual on
$G+uD$. In particular it requires $\|R\|_\infty\le75{,}000{,}000$
and $\|SD\|_\infty\le2/25$.

At the very first additional date, year 200,250, the latter norm for
$m=1000$ is about **0.09470914**, above 0.08. The next six dates pass.
Out of the [200 extra dates](tail.json), 192 fail the quadratic
coefficient test, 179 fail the quartic residual test, and 194 fail
at least one. These counts describe the particular generated cubics.
The [integer reproduction](../../../checks/stress.py) multiplies the
saved [cubic coefficient](cubic.txt.xz) by the measured direction
from the [first new pair](200250.txt.xz) and verifies the violation.
The remaining dates can be replayed from the saved frame run below.

We selected 375 **after** observing the failure. The [second driver](../../../formal/million/pilots/extended.py)
specializes the direction and the allowed interval for $t$ while keeping
the same residual tolerances and coefficient limits. The largest
[quadratic coefficient norm](frames/estimates.json) was 48,627,046
rounded up and the largest quartic residual was below 0.067947.
This gives a verified range, with no assertion of optimality.

## When the estimate itself fails

Rejection of a cubic alone cannot refute the bound. The [two integer
vectors](examples.json) give direct counterexamples at $t=1000$. Write
$B=2^{96}L(1000)$ with integer entries. For each vector $x$, the
[proof](../../../formal/million/pilots/FrameExample.lean) verifies

$$
\max_i |(Bx)_i| \le 2^{96}\cdot1{,}000{,}000{,}001,\qquad
|x_4| > 600{,}000{,}000\cdot1{,}000{,}000{,}001 .
$$

Coordinates are numbered from zero. The [pair at year 247,000](247000.txt.xz)
gives a norm ratio above 614 million and the [pair at year 250,000](250000.txt.xz)
gives one above 828 million. To find the vectors, use the signs of row
four of a numerical inverse, solve for a right side of those signs
times $10^9$, round to integers and correct twice using the exact
residual. Verification needs only the supplied integers. The dates
are linked to the matrix bytes by the [manifest](frames/manifest.json)
and the pair digests in [estimates.json](frames/estimates.json).
The [fresh import](negative/import.txt) states the compiled assumption.
These are examples, without a claim about the earliest possible failure.

## Reproduce the checks

From the application directory, the first command checks the reports
and recomputes the counterexamples using only the Python standard
library. The other commands use [the prepared engine](../../../formal/million/pilots/README.md)
and Lean. The counterexamples alone need no bulk data.

```sh
python3 -B -m checks.stress
t=formal/million/pilots
python3 -B "$t/counterexample.py" "$engine" "$out/examples"
python3 -B "$t/counterexample.py" "$engine" "$out/examples" --audit
```

To regenerate the scaled tests, use the numerical survey `"$p/long"`,
all [checkpoints](../../external/TRANSFER.md) through 250,000 and NumPy.
The final line recomputes the original cubic estimates for all 200 new
dates, including the rejections. Allow several CPU-minutes.

```sh
args=("$engine" "$p/long" "$out/more-frames" --inputs "$checkpoints" --through 250000)
python3 -B "$t/extended.py" frames "${args[@]}" --controls
python3 -B "$t/extended.py" frames "${args[@]}" --audit --replay
args=("$engine" "$out/more-frames" "$out/more-inverse")
python3 -B "$t/extended.py" inverse "${args[@]}"
python3 -B "$t/extended.py" inverse "${args[@]}" --audit
python3 -B -m checks.stress --replay "$out/more-frames"
```
