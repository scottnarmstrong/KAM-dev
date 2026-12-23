# Closest approach of Neptune and Pluto

The [external run](../README.md) for the full ten-body model places
the minimum separation over the first 250,000 years at about
**17.25942213 AU**. It occurs about **237,190.67604 Julian years**
after the epoch. Precision here is for the specified mathematical
model and its tiny initial box. It does not describe the uncertainty
in predicting the actual positions of either body.

Run the following checks from `applications/planetary-stability`.
They use only Python 3.10+ and the standard library.

```sh
python3 -B -m checks.minimum
python3 -B -m checks.test_minimum
```

The [first script](../../../checks/minimum.py) assumes the external
[orbit and error bounds](../exact/report-250000-integration.json) and
the [global search](../exact/report-250000-approach.json). It checks
the remaining minimization by rational arithmetic. The
[tests](../../../checks/test_minimum.py) also try altered coefficients,
a missing piece, false error bounds and a displaced time interval.
Neither command verifies the external solver's step estimates in Lean.

## From 250,000 years to a single year

1. Bounds on the motion and the annual records leave 22 years to
   examine more closely. The global search leaves only the interval
   from 237190.609375 to 237190.7421875.
2. With the [trace code](../../../tests/trace.inc) we replayed
   years 237,000 through 237,250. Both checkpoints, the ten 25-year
   summaries and the annual observations matched the original run.
   The [extraction record](pieces-237000-237250.json) lists their
   digests and the digest of the 128 polynomials for year 237,190.
3. [The original refinement](../../../continuation/closest.py)
   enclosed the zeros of the derivative of squared distance. It
   considered all 19 polynomials touching the search window, including
   two touching just at its ends. One candidate interval survived.
   The [result](../../closest-250000.json) records rational endpoints
   for time and distance and an upper bound of 0.000115 seconds on the
   width of the time bracket.

## Independent arithmetic check

The [text data](pieces-237000-237250.txt.xz) have one row per step.
The first two columns are the start tick and the exponent 2 for a
step of $2^{-2}$ scaled time units. Then come 69 triples giving
the coordinates of Pluto minus Neptune in ascending powers of a
parameter from 0 to 1. Divide the signed integers by $2^{160}$.
The script serializes the two unsigned 64-bit header fields and
the signed 192-bit coefficients in little-endian order to recover
the exact [trace hash](sources.sha256). It checks the replayed
block data against the [long log](../../ledger/logs/to250000.txt.xz).

One year is 32 scaled time units. In these units each differentiation
of the polynomial with respect to time introduces a factor of 4. With
$q$ the relative position, $v$ its derivative and $a$ its second
derivative, write $s = q\cdot q$. Then

$$
s' = 2 q\cdot v,\qquad s''=2(v\cdot v + q\cdot a).
$$

The script reconstructs the component error allowances from the
external comparison, adds them to the polynomial enclosures, and
uses exact rational interval operations. It verifies $s''>0$ on
all 17 pieces of positive length in the search window. The derivative
is negative and positive respectively at the two ends of the reported
narrow bracket. Strict convexity gives one minimum there. Its value
is bounded above by the midpoint value. For a lower bound subtract
an upper bound on $|s'|$ times half the bracket length in scaled time,
then compare to the squares of the two proposed distance bounds.
This checks the claimed bracket without repeating the root search.

## Repeating the trace

The following commands require the complete four-part archive and
the original build, as in the
[external instructions](../../../continuation/README.md#continue-the-external-calculation-to-250000-years).
They compile and run a tracing solver for the selected 250-year interval.
On this machine the refinement took several CPU-minutes.

```sh
parts=(results/main results/to150000 results/to200000 results/to250000)
python3 -B continuation/closest.py "${parts[@]}" --production --rho 1e-27 \
  --dir audit/pieces250000 --extract --exact > audit/first-minimum.json
python3 -B continuation/closest.py "${parts[@]}" --production --rho 1e-27 \
  --dir audit/pieces250000 --exact > audit/repeat-minimum.json
cmp audit/first-minimum.json audit/repeat-minimum.json
```

When comparing with the published result, check the trace hash, the
endpoints, the block summaries and the numerical fields. A compiler
change can alter the tracing executable's own digest.
