# Errata and deviations

The three applications use published inputs to specify mathematical models. A deviation
here is one modelling choice applied throughout one example. No defect in a cited
source is alleged. The counts concern only this application.

| Input source | Errata reported | Model choices |
|---|---:|---:|
| JPL Horizons and DE440 | 0 | 1 |
| Orosz et al., Table 7 | 0 | 1 |
| Goździewski and Migaszewski, Table 1 | 0 | 1 |
| **Total** | **0** | **3** |

### Solar System

We take the [geometric DE441 states](../inputs/) at JD 2440400.5 TDB and the
[DE440 parameters](https://ssd.jpl.nasa.gov/astro_par.html) as fixed inputs to an
isolated Newtonian ten-body problem. The [conversion](../src/model.py) uses the ecliptic
of J2000, 149597870.7 km per AU and 365.25 days per year. The ephemeris includes effects
outside these equations. In particular Earth and the Moon contribute one mass in this
model. A bound on the model does not bound the difference from the ephemeris.

### Kepler-47

We treat the [Table 7 decimals](../exoplanets/kepler47/table7.txt) as exact,
use $k=0.01720209895$ and evolve the five point masses with the Newtonian equations.
The internal axes $(x,z,-y)$ preserve orientation and the relative coordinates take
star A as origin. The [stellar shells](../README.md#kepler-47) use the centre of mass
of the two stars. The comparison with a box of nearby initial states holds the
masses fixed.

### HR 8799

We take the displayed masses of [the published fit](https://arxiv.org/abs/2009.07006)
and construct a nearby planar orbit periodic up to rotation. The
[spatial box](../exoplanets/hr8799/stability/basic.json) is about a specified numerical
centre associated with that construction. The observed system is not known to be
in this box.

### Scope of the checks

This work does not claim to formalize an existing theorem from these papers. The
[report guide](../reports/README.md) distinguishes local decisions, finite table
checks, conditional implications, external estimates and Lean results from the epoch.
The 10,000 CPU-hour figure is a planning extrapolation from measured tasks.
