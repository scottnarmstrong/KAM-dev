/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import HD11964.CellCauchy
public import HD11964.ChiHD
public import HD11964.ChiRot
public import HD11964.ChiSmooth
public import HD11964.Cover
public import HD11964.CoverPlan
public import HD11964.Generator
public import HD11964.Glue
public import HD11964.Homological
public import HD11964.Holo
public import HD11964.HoloExt
public import HD11964.HoloG2
public import HD11964.HoloGlue
public import HD11964.HoloSlab
public import HD11964.ParamIntegral
public import HD11964.NoCrossing
public import HD11964.NoCrossingObs
public import HD11964.ReducedRange
public import HD11964.Rung2
public import HD11964.TailAniso
public import HD11964.TailBound
public import HD11964.TailSum
public import HD11964.Threshold

/-!
# HD 11964 (application package root)

The modules of the HD 11964 application (decision D51; opt-in, outside the core build). Phase 2,
part A: the action box, `B = Λ_c` and the data of LP-LIFT (`HD11964.Threshold`); the certificate
region `R(d)` and no orbit crossing given the certificate's bounds on it (`HD11964.NoCrossing`). The
bridge from a certified Λ-drift to no orbit crossing is in the core (`KAM.Application.LambdaDrift`).
Phase 2, the cover: the cover lemma for affine cells (`HD11964.Cover`) and the fitted 50-cell plan
of `R(1/500)` with its decided check (`HD11964.CoverPlan`). The pieces of the cell check
(HD11964-LEMMAS): the Cauchy bound for the slow derivatives (`HD11964.CellCauchy`), the exact
generator and its certified remainder (`HD11964.Generator`), and the consumer glue to
`noCrossing_of_regionBounds` (`HD11964.Glue`). The generator's smoothness and the order-2
homological equation (HD11964-CHI): smooth parametric integrals (`HD11964.ParamIntegral`), `χ*`
smooth on angle-saturated sets (`HD11964.ChiSmooth`), `{χ*, h} = Π_S P` and the pure tails
(`HD11964.Homological`), and the HD 11964 instance (`HD11964.ChiHD`). The rotation invariance of
`F` and the tails (HD11964-ROT): `hFrot` for HD 11964 and the assembled no-crossing statement from
the cell bounds (`HD11964.ChiRot`), the tail weight of a box mode set (`HD11964.TailSum`), and the
tails `T₁`, `T₂` from Fourier decay on a strip (`HD11964.TailBound`) and on an anisotropic strip
(`HD11964.TailAniso`). The complex extension of `P` (HD11964-HOLO): the complexified chart and
perturbation, and the Kepler contraction on the strip (`HD11964.Holo`) and on the per-slab strips
(`HD11964.HoloSlab`); the fully complexified perturbation, analytic at every point with the chart
conditions, periodic and equal to `P` at real points, on the per-slab strips, and the cell-to-slab
check (`HD11964.HoloExt`); the real derivatives of `P` as complex derivatives and the extension of
`G₂` on the per-slab strips (`HD11964.HoloG2`); (1b) on any strip from an enclosure and the
representatives in `holoDomHD` (`HD11964.HoloGlue`).

The reduced-mass bridge (scoping note §4): the reduced Delaunay actions and the analytic range of
`G - Λ` on `R(r)` (`HD11964.ReducedRange`), and no orbit crossing with the first exit driven by
them (`HD11964.NoCrossingObs`). The rung `T = 10²` yr with the reduced-mass observable: the drift
data, the headline statement and its reduction to the layer's per-cell outputs (`HD11964.Rung2`).
-/
