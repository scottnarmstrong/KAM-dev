# A small spatial neighborhood in the HR 8799 model

The [calculation](../../notes/confinement.pdf) concerns one star and four
planets e, d, c, b. It starts near a **constructed relative periodic orbit**.
In scaled coordinates the orbit returns to a common rotation of its initial
state after 75 units of time, about 412.96 Julian years. This is a separate
external calculation. The two-star example is [Kepler-47](../kepler47/README.md).

The equations include every Newtonian pair interaction with fixed
[parameters](epoch.py). The mass scale follows
[Goździewski and Migaszewski, Table 1](https://arxiv.org/abs/2009.07006)
and [IAU Resolution B3](https://www.iau.org/static/resolutions/IAU2015_English.pdf).
Read the first 16 entries of `x` in [the centre](twist/focus/center.json)
as integers divided by $2^{320}$. They give the eight planar relative
position components followed by the eight planar velocities. Add the four
vertical positions and four vertical velocities, all zero. The last entry
of `x` gives the tangent of half the return angle in the same fixed-point
format. The position unit is 36 AU. The velocity unit is 36 AU per
5.50607305577 Julian years.

## What the bounds say

Take the maximum absolute difference in **all 24 components**. The
two examples from [the rational comparison](stability/basic.json) below
illustrate the size of the allowed neighborhoods.

| Component radius | Time in each direction | Initial allowance per position component |
|---:|---:|---:|
| $10^{-14}$ | 1 million years | 5.39 cm |
| $10^{-16}$ | 10 billion years | 0.539 mm |

Throughout the indicated times, the calculation gives distances greater
than 13.79999 AU from the star and greater than 11.61999 AU between planets.
The bound allows a time shift and a common rotation when comparing with the
reference orbit. The radii are much smaller than the uncertainty in a fit to
observations. The [technical note](../../notes/confinement.tex) explains the
mathematical argument. The checks use external interval and rational
arithmetic. There is no Lean theorem for this example here.

## Reproduce the arithmetic

Use a fresh copy of this directory in the application and Python with
`python-flint==0.9.0`. The historical comparison data are small. The Gauss
table generated locally is about 79 MiB. Full reconstruction takes several
CPU-minutes on a recent x86 processor. From `applications/planetary-stability`,

```sh
cd exoplanets/hr8799
python3 -B -c "import flint; print(flint.__version__)"
python3 -B stability/test_checks.py
python3 -B stability/effective.py --scalar
mkdir twist/panels
python3 -B twist/panels.py twist/focus/center.json twist/panels
(cd twist && sha256sum --quiet -c panels.sha256)
python3 -B stability/effective.py --out verified.json
```

1. [basics.py](twist/basics.py) checks units, exact mass parameters, fixed
   coordinates and the shift from the [dyadic proposal](orbit/proposal.json).
   [series.py](twist/series.py) encloses Taylor coefficients through degree
   112 on 600 time intervals and bounds the tail. It checks all four
   distances to the star and all six interplanetary distances, subdividing
   the time interval if the first polynomial estimate is too coarse.
2. [panels.py](twist/panels.py) generates the table of position and variation
   samples at 34 Gauss nodes per interval and a file with the return data.
   [close.py](twist/close.py) checks the projected return by contraction.
   [levels.py](twist/levels.py) checks that the omitted two velocities are
   determined by the conserved energy and vertical angular momentum.
3. [modes.py](twist/modes.py) encloses the ten oscillatory pairs.
   [frame.py](stability/frame.py) reconstructs the moving frame and verifies
   its bounds. [effective.py](stability/effective.py) checks 5,920 quadratic
   divisors and the five rational bounds in the note. With `--scalar` it
   only checks the final comparisons given the stated constants.
4. The full command compares every mathematical field with the historical
   [result](stability/basic.json). The original `archive_sha256` referred to
   a larger group of calculations on the same orbit. The fresh output
   replaces that field with `panels_sha256`, the digest of the [four-file
   manifest](twist/panels.sha256) for this calculation. A different FLINT
   version can change the bytes and requires a separate check. Our
   [regenerated result](../../reports/hr8799-reproduction.json) agrees
   on every field other than the manifest reference. The 600 panels
   took 434 CPU-seconds to rebuild. The check then took 7 CPU-seconds.
