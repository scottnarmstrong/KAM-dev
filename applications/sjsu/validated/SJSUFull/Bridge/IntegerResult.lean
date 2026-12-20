/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Bridge.PlanarResult
public import SJSUFull.Polynomial.PackedRecords
import Mathlib.Tactic.NormNum

/-!
The proposed planar project result from a finite family of integer data.
The external million-year run has not been reduced to these probes in Lean.
-/
public section
noncomputable section
namespace SJSUAnalysis.PlanarBridge
open Canonical Orbital PlanarModel PlanarRecords

theorem packedMillion (test : SJSUPacked.FullTest) {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^21) : Million z :=
  transfer scaling (by norm_num) (by norm_num) (SJSUPacked.physicalMillion test hx)

theorem packedMillionExact (test : SJSUPacked.FullTest) :
    Million (fromPhysical l ν c center) := by
  apply packedMillion test
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem packedMillionBox (test : SJSUPacked.FullTest) {z : Phase 2}
    (hx : ‖z-anchor‖ ≤ 7/10^24) : Million z :=
  packedMillion test (canonical_box hx)

end SJSUAnalysis.PlanarBridge
end
