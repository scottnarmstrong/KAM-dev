# A larger region of correlated initial conditions

The million-year planar proof starts with a cube of radius $10^{-21}$ in each of 12 physical coordinates at fixed masses. The same orbit calculation controls a larger region if we let the coordinates vary together. The [volume theorem](../../validated/SJSUFull/Directions/Volume.lean) gives a factor greater than $10^{47}$ relative to that small cube. The region remains extremely narrow in some directions.

The [completed planar proof](../recorded/README.md) gives **±1,000,000 years**. The [region theorem](Region1000000.lean.in) uses all 800 orbit decisions plus [one check of both starting frames](../SJSUNative/Alignment.lean). See [SJSU HQ](../../../../docs/SJSU.md) for the physical bounds. This additional check works on any completed prefix of the [million-year schedule](../../validated/SJSUFull/Schedule/Input.lean), up to 400 blocks in each direction. It does not extend the duration. There is no change to the masses or the equations of motion. The bounds on all six pairwise distances and all six orbital elements stay the same.

## Which initial states are included?

Write $x_*$ for the physical center. Use heliocentric positions in AU followed by velocities in AU/year. Each group is ordered by Jupiter, Saturn and Uranus, with the two planar components adjacent. Let $X$ be the [integer matrix `coefficients`](../../validated/SJSUFull/Directions/Data.lean) and let $A=X/2^{100}$. Use the maximum absolute coordinate for every norm. The [region](../../validated/SJSUFull/Directions/Region.lean) consists of all

$$
x=x_*+Au+e,\qquad
\lVert u\rVert_\infty\le 1,\qquad
\lVert e\rVert_\infty\le 10^{-21}-9\cdot10^{-22}\lVert u\rVert_\infty.
$$

Taking $u=0$ recovers the original cube. Every point $x_*+Au$ carries an additional cube of radius at least $10^{-22}$. A [specific corner](../../validated/SJSUFull/Directions/Width.lean) changes Saturn's second position coordinate by $9521745718079779/2^{100}$ AU, about $7.5113\cdot10^{-15}$ AU. The other coordinates also change. This gives no guarantee for changing Saturn alone by that amount.

## Why this works

The physical cube fits inside the transported frame at the epoch. Converting every physical perturbation with a single worst-case inverse bound overlooks directions that cost much less in frame coordinates. We choose a single physical matrix $A$ and supply *two* candidate preimages, one for each direction in time.

For a starting frame $F_s$, write $U_s$ for the proposed preimage matrix. Let $S_+$ be the identity and $S_-$ reverse just the six velocity components. The [row tests](../../validated/SJSUFull/Directions/Rows.lean) use integer arithmetic to verify

$$
\lVert U_+\rVert_\infty\le 7.74\cdot10^{-15},\qquad
\lVert U_-\rVert_\infty\le 7.36\cdot10^{-15},\qquad
\lVert S_s A-F_sU_s\rVert_\infty\le10^{-25}.
$$

The [entry proof](../../validated/SJSUFull/Directions/Entry.lean) spends the old inverse bound only on the small conversion error, epoch rounding and $e$. Together with $U_su$, this fits the old radius in both starting frames. [The orbit proof](../../validated/SJSUFull/Directions/Orbit.lean) uses the same accepted steps and joins as before.

A [lower triangular multiplier](../../validated/SJSUFull/Directions/Elimination.lean) converts $X$ to an upper triangular matrix. Lean [checks the two triangular forms and computes the determinant](../../validated/SJSUFull/Directions/Determinant.lean) in its kernel. The [coordinate identification](../../validated/SJSUFull/Directions/Coordinates.lean) and change of variables give the volume ratio of the inner parallelotope $x_*+A[-1,1]^{12}$ to the original cube,

$$
\frac{|\det X|\,10^{252}}{2^{1200}}
\ \approx\ 1.1178915341247\cdot10^{47}.
$$

The simple [lower bound for initial states satisfying the orbital conclusion](../../validated/SJSUFull/Directions/Conclusion.lean) uses $1.11789\cdot10^{47}$. All these implications and the geometry use at most the three standard Lean axioms.

## Inspect the million-year result

From `applications/sjsu/native`, run `python3 -I region/record.py`. It checks the source digests and reconstructs the axiom lists of `physical`, `exampleOrbit` and `volume` against [the recorded hashes](receipt.json). Add `--report` to print those lists. This inspection uses no Lean execution. To reproduce the proof, run the [base calculation](../recorded/README.md#independently-check-the-same-conclusion) and apply the following check.

## Apply the check to a completed run

From `applications/sjsu/native`, follow the [build and first-pair instructions](../README.md#reproduce-the-first-pair-of-million-year-blocks). With `work` set as there and using a fresh destination outside the checkout, engine and plan, run

```sh
python3 -I region/replay.py --source 1
python3 -I region/replay.py --out "$work/first" --dest "$work/first-region"
```

For a completed million-year plan, replace `"$work/first"` with the path of the audited plan. The recorded proof instructions use `"$work/recorded"` and the [main driver instructions](../README.md#reproduce-the-first-pair-of-million-year-blocks) use `"$work/million"`. Choose a fresh destination in either case. The [command](replay.py) audits the existing proof jobs, runs [one additional compiled decision](../SJSUNative/Alignment.lean) on the first frame in each table and checks the resulting assumptions on all three conclusions. The decision tests both frames together. No trajectory steps are repeated. The [first-pair example](../SJSUNative/Region2500.lean) uses three compiler assumptions. The same construction on all 400 pairs uses 801. The output directory contains the Lean sources, reports, compiled modules and a record of the input digests.

The region of possible starting states depends on the specific starting frames. The procedure here applies only to the original planar schedule. The cluster plans for longer durations have different frames, tolerances and starting radii.
