# Errata and deviations

This application uses published numerical inputs for a new initial-value problem. It does not formalize a stability theorem from either source. An erratum would mean a false statement in a source. Each entry below records one interpretation or choice of model, counted once across all uses. No erratum is claimed. The closed short results `SJSUAnalysis.PlanarBridge.shortExact`, `shortPhysical` and `shortBox` use only Lean's standard axioms. The long-interval results have additional explicit hypotheses on numerical witnesses.

| Inputs | Errata | Deviations |
|---|---:|---:|
| Sansottera, Locatelli and Giorgilli, Table 1 | 0 | 1 |
| JPL Horizons and DE440 parameters | 0 | 1 |
| Total | 0 | 2 |

## Sansottera, Locatelli and Giorgilli

### Errata

None reported.

### Deviations

1. **Table 1 and Section 2 of [arXiv:1010.2609v1](https://arxiv.org/pdf/1010.2609v1#page=6).** The planar model treats the printed decimals as exact and uses the Poincaré reading in the project's [integration script](../../scripts/nbody.py). In particular the Kepler velocity from the table is $(1+c_i)b_i$ where $c_i=m_i/m_0$ and $b_i$ is the barycentric planetary velocity. The Sun-relative velocity is $b_i+\sum_j c_j b_j$. This choice fixes the center in [Table.lean](../SJSUFull/Analysis/Table.lean). A direct osculating reading would change the initial-value problem. The physical elements in the conclusion always use the Sun-relative velocity.

## JPL Horizons and DE440 parameters

### Errata

None reported.

### Deviations

1. **[Horizons](https://ssd.jpl.nasa.gov/horizons/manual.html), geometric state vectors at JD 2440400.5 TDB, and [the DE440 parameters](https://ssd.jpl.nasa.gov/astro_par.html).** The spatial example starts at the printed DE441 Sun-relative positions and velocities of the planetary system barycenters 5, 6 and 7, in the ecliptic of J2000. It uses 365.25 days per year and 149597870.7 km per AU. In order of Sun, Jupiter, Saturn and Uranus the adopted gravitational parameters in km³/s² are 132712440041.279419, 126712764.1, 37940584.8418 and 5794556.4. The literals in [SpatialData.lean](../SJSUFull/Analysis/SpatialData.lean) and [Models.lean](../SJSUFull/Analysis/Models.lean) define a four-point-mass model. Its subsequent evolution omits the other forces in the ephemeris. Lean concerns the supplied numbers and equations. It does not verify the provenance or measurement accuracy of the data.
