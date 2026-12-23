# Mathematical notes

These technical notes are under construction. AI assisted with the writing and checks.
The prose has had no peer review or mechanical verification. The PDFs explain
the calculations. The [claim table](../README.md#what-has-been-checked) and
[run records](../reports/README.md) identify the separate checks and dates.
This guide associates topics with proof sources. It makes no claim that the
documents and Lean declarations are equivalent.

## The ten-body initial value problem

[Error estimates for a ten-body integration](validation.pdf) · [TeX](validation.tex)

* Sections 1–9 give the equations, the moving basis, polynomial defects, and
  arithmetic. Sections 21–28 explain varying radii and changes of frame. The
  separate [external interval runs](../reports/README.md#follow-one-claim-through-the-records)
  use this approach. For the Lean route see [SizePath](../formal/SS9L/SizePath.lean)
  and [SizeResult](../formal/SS9L/SizeResult.lean). A conditional argument needs
  accepted inputs on the entire interval.
* The two `fixed.hpp` headers refer to [PROOF.md](../PROOF.md). See
  [Section 8](integer.tex) for the arithmetic formulas and
  [guards.py](../validate/guards.py) for the range checks.
* Sections 10–20 and 31–34 contain additional estimates for elements, angles,
  approaches and exchanges of radial order. The external Jacobi elements and
  the heliocentric axes in the million-year Lean goal have different definitions.
  Sections 29–30 discuss finite rational hypotheses, including
  [Trace](../formal/SS9/Trace.lean) and [TenBody](../formal/SS9/TenBody.lean).
* The final sections discuss a different six-body model or extra geometric
  comparisons. Those calculations are outside the ten-body allocation.
  The notes retain references to earlier experiments and auxiliary source
  files. Some of those files and the bulk integrations are outside this
  application. Use the [current build instructions](../formal/README.md)
  for a reproducible proof test.

## A binary with three planets

[Five separated orbits in the Kepler-47 model](kepler47.pdf) · [TeX](kepler47.tex)

The numerical bounds and complete osculating ellipses in Sections 1–6 use
[external interval calculations](../exoplanets/kepler47/README.md). The Lean
statement in Section 6 uses [the printed table](../formal/k47/Table7.lean),
[the equations](../formal/K47N/Binary.lean) and
[the five shells](../formal/k47/Shells.lean). Section 7 explains the projected
crossing argument. See [the proof guide](../formal/k47/README.md) for the
completed intervals, assumptions and repeat instructions.

## HR 8799

[Spatial confinement near a resonant orbit](confinement.pdf) · [TeX](confinement.tex)

The note gives the model, the return up to rotation, the local transverse
coordinates, and the estimates used in the [confinement calculation](../exoplanets/hr8799/README.md).
The comparison is an external interval and rational calculation on a
constructed orbit near a fit. The solar and binary Lean checkers do not
establish this result.

## Building the notes

Use a TeX installation with pdfLaTeX, Latin Modern and the packages in
[style.tex](style.tex). From this directory use `bash compile.sh validation`,
`bash compile.sh kepler47` or `bash compile.sh confinement`. Each command runs two passes and replaces the local
PDF after successful compilation. Third-party papers are cited in the notes
and [credits](../NOTICE.md). No source-paper PDF is bundled.
