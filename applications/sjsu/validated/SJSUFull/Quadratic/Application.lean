/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Tables
public import SJSUFull.Quadratic.Estimates
public import SJSUFull.Quadratic.Volume
import Mathlib.Tactic.NormNum

/-!
Million-year consequences for the planar system. The hypothesis requires
the local numerical records for all steps. The summary tables alone cannot
supply those records. The three boxes specify alternative initial data.
-/

public section
noncomputable section
namespace SJSUQuadratic.Planar
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge
open SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords SJSURational SJSURational.Planar

/-- Two families of checked polynomials and vertices with the prescribed
centres and frames at time zero. -/
@[expose] def Validated : Prop :=
  Finite.Both Finite.Tables.forward Finite.Tables.backward

variable (h : Validated)
include h

theorem fullExact : FullMillion (fromPhysical l ν c center) :=
  Finite.exactOrbit
    (Finite.Both.physicalTest h Finite.Tables.forwardOk Finite.Tables.backwardOk) (by norm_num)

theorem fullPhysical {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^15) : FullMillion z := by
  apply Finite.physical
    (Finite.Both.physicalTest h Finite.Tables.forwardOk Finite.Tables.backwardOk)
  push_cast
  exact hx

theorem fullCanonical {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ 1/10^17) : FullMillion z := by
  apply Finite.canonicalProjected
    (Finite.Both.projected h Finite.Tables.forwardOk Finite.Tables.backwardOk)
  push_cast
  exact hx

/-- The centre in this statement is a specified vector of twelve dyadics.
There is no floating-point evaluation in its definition. -/
theorem fullFrozen {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-readPoint Finite.Seed.frozen‖ ≤ 1/10^15) :
    FullMillion z := by
  apply Finite.shifted (Finite.Both.frozen h Finite.Tables.forwardOk Finite.Tables.backwardOk)
  push_cast
  exact hx

/-- The two projected cubes use different inverses. -/
theorem fullInside {z : Canonical.Phase 2} (hx : Finite.Inside (Canonical.input l μ ν z)) :
    FullMillion z :=
  Finite.Both.inside h Finite.Tables.forwardOk Finite.Tables.backwardOk hx

/-- All twelve coefficients of the displacement may vary independently
in the unit interval about zero. The physical displacements are correlated. -/
theorem fullCorrelated {z : Canonical.Phase 2} {t : Phase} (ht : ‖t‖ ≤ 1)
    (hx : Canonical.input l μ ν z = center + readMap Finite.Seed.shape t) :
    FullMillion z := by
  apply fullInside h
  rw [hx]
  exact Finite.Seed.inBoth ht

end SJSUQuadratic.Planar
end
