/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Bridge.BarycentricResult
public import SJSUFull.Bridge.PairedResult
public import SJSUFull.Bridge.IntegerResult
public import SJSUFull.Bridge.PlanarRatResult
public import SJSUFull.Bridge.SpatialRatResult
public import SJSUFull.Bridge.LongResult
import Mathlib.Tactic.NormNum

/-!
Statements in the project's variables, with barycentric Newton equations,
uniqueness in the moving-Sun variables, osculating elements and all six distances.
The statements for a quarter year each way are proved without numerical hypotheses.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Canonical Orbital

namespace PlanarBridge
open PlanarModel PlanarRecords

theorem shortExact :
    FourBody ν μ (fromPhysical l ν c center) (-(l/4)) (l/4) bands millionFloors :=
  reconstruct scaling planarClearances halfYearExact

theorem shortPhysical {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^22) :
    FourBody ν μ z (-(l/4)) (l/4) bands millionFloors :=
  reconstruct scaling planarClearances (halfYear hx)

theorem shortBox {z : Phase 2} (hx : ‖z-anchor‖ ≤ 6/10^25) :
    FourBody ν μ z (-(l/4)) (l/4) bands millionFloors :=
  reconstruct scaling planarClearances (halfYearBox hx)

@[expose] def FullMillion (z : Phase 2) :=
  FourBody ν μ z (l*(-1000000)) (l*1000000) bands millionFloors

theorem fullMillion (h : SJSUPacked.FullTest) {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^21) : FullMillion z :=
  reconstruct scaling planarClearances (packedMillion h hx)

theorem fullMillionExact (h : SJSUPacked.FullTest) :
    FullMillion (fromPhysical l ν c center) :=
  reconstruct scaling planarClearances (packedMillionExact h)

theorem fullMillionBox (h : SJSUPacked.FullTest) {z : Phase 2}
    (hx : ‖z-anchor‖ ≤ 7/10^24) : FullMillion z :=
  fullMillion h (canonical_box hx)

theorem fullMillionRational (h : SJSURational.Planar.Test) {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^21) : FullMillion z :=
  reconstruct scaling planarClearances (rationalMillion h hx)

@[expose] def longFloors : Floors :=
  ⟨481327/100000,851529/100000,1752828/100000,
    291373/100000,1192672/100000,692029/100000⟩

theorem longClearances : Clearances longFloors SJSURational.Long.bands := by
  constructor <;> norm_num [longFloors,SJSURational.Long.bands,three,Band.peri,Band.apo]

theorem fullTenMillion (h : SJSURational.Ten.Test) {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^25) :
    FourBody ν μ z 0 (l*10000000) SJSURational.Long.bands longFloors :=
  reconstruct scaling longClearances (tenMillion h hx)

theorem fullBillion (h : SJSURational.Billion.Test) {z : Phase 2}
    (hx : ‖input l μ ν z-center‖ ≤ 1/10^31) :
    FourBody ν μ z 0 (l*1000000000) SJSURational.Long.bands longFloors :=
  reconstruct scaling longClearances (billion h hx)

end PlanarBridge

namespace SpatialBridge
open SpatialModel SpatialRecords

@[expose] def FullMillion (z : Phase 3) :=
  FourBody ν μ z (l*(-1000000)) (l*1000000) bands millionFloors

theorem fullMillion (h : SJSURational.Spatial.Test) {z : Phase 3}
    (hx : ‖input l μ ν z-center‖ ≤ 5/10^22) : FullMillion z :=
  reconstruct scaling spatialClearances (rationalMillion h hx)

theorem fullMillionExact (h : SJSURational.Spatial.Test) :
    FullMillion (fromPhysical l ν c center) :=
  reconstruct scaling spatialClearances (rationalMillionExact h)

end SpatialBridge
end SJSUAnalysis
end
