# Data, methods and attribution

The [repository licence](../../LICENSE) is Apache 2.0. A [copy](formal/LICENSE) accompanies
the adapted Lean work. Existing source notices remain in effect. Please credit the authors
and the data providers below when using the corresponding models. The code licence does
not change third-party rights in publications, ephemerides or other source data.

### Ten-body calculation

The approach develops the [SJSU application](../sjsu/README.md) in Scott Armstrong and
Zohar Komargodski's KAM project. The moving-frame comparison, validation of fixed-point
polynomials and design of the Lean proof draw on the
[validated SJSU sources](https://github.com/scottnarmstrong/KAM-dev/tree/a9920dffaf2e006c46ef2af3f505288db31a62ab/applications/sjsu/validated).
The development adapts the signed limb primitives and arguments for second-order
estimates, existence, gluing and Newtonian force bounds. It also adapts the
[polynomial and matrix arguments](https://github.com/scottnarmstrong/KAM-dev/tree/a5e39faadf1ac4d2cbb800853d2f1e0931060d0a/applications/sjsu/validated/SJSUFull/Rational).
Changes include nine orbiting systems, variable step lengths, a linear map on 54
coordinates, a direct approximate inverse test, and new algebraic force and numerical
bounds. The four-body result is independent of the ten-body trajectory. We thank
Jaume for suggesting the use of an external generator with compiled Lean decisions.

The nine [vector files](inputs/) include the query URLs and geometric states from
[NASA/JPL Horizons](https://ssd-api.jpl.nasa.gov/doc/horizons.html). Files 5, 6 and
7 came from the archived SJSU spatial inputs. [JPL's astrodynamic parameters](https://ssd.jpl.nasa.gov/astro_par.html)
supply the DE440 gravitational parameters. The [model conversion](src/model.py)
specifies the AU and Julian year. The interval analysis and conclusions are ours.

For related stability questions see [Zhivkov and Tounchev, pp. 2–3 and Table 1](https://arxiv.org/pdf/2206.13467)
and the [published abstract](https://geometry.imbm.bas.bg/proceedings/Proceedings_files/vol27/Zhivkov_Abs.pdf).
Epochs, perturbation radii and conventions for comparing semimajor axes matter. The
Pluto angle convention follows [Malhotra and Ito, Eq. (1)](https://doi.org/10.3847/1538-4357/adacd9).
See also [their work on Pluto's resonances](https://pmc.ncbi.nlm.nih.gov/articles/PMC9169662/).

### Kepler-47

[Orosz et al. (2019), Table 7](https://arxiv.org/pdf/1904.07255#page=53) gives
the 35 decimal inputs at BJD 2454965.000. [Page 13](https://arxiv.org/pdf/1904.07255#page=13)
gives the Gaussian gravitational constant. [Table 8](https://arxiv.org/pdf/1904.07255#page=54)
provides a check of the ordering and units. We use these data to specify a new
initial-value problem.

### HR 8799

The model starts from the four-planet fit in
[Goździewski and Migaszewski, Table 1](https://arxiv.org/abs/2009.07006) and
[IAU Resolution B3](https://www.iau.org/static/resolutions/IAU2015_English.pdf).
The local KAM argument uses [Chierchia and Koudjinan, Theorem 4](https://arxiv.org/pdf/2010.13243).
See [Kapela and Simó](https://arxiv.org/abs/1105.3235) for a related numerical approach.
The external interval computation uses Python-FLINT 0.9.0. No third-party library
binaries are distributed here.
