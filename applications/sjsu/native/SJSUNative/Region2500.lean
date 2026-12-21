/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUNative.Alignment
public import SJSUNative.Through2500

/-!
Apply both starting-frame tests to the completed 2,500-year proof in
each time direction. The volume and explicit displacement are measured
in physical coordinates at fixed masses.
-/

public section
noncomputable section
namespace SJSUNative.Region2500
open SJSUDirections SJSUAnalysis SJSUAnalysis.PlanarModel
open SJSUReplay.Method SJSUPacked MeasureTheory

theorem physical {x : Phase} (hx : region x) :
    Result (2500*(1 : ℕ)) (fromPhysical l ν c x) :=
  overRegion Through2500.completed Alignment.verified hx

theorem exampleOrbit : Result (2500*(1 : ℕ))
    (fromPhysical l ν c (center + shift witness)) :=
  atWitness Through2500.completed Alignment.verified

theorem volume (m : Measure Phase) [m.IsAddHaarMeasure] :
    ENNReal.ofReal (111789 * 10^42) * m {x | ‖x-center‖ ≤ 1/10^21} ≤
      m {x | Result (2500*(1 : ℕ)) (fromPhysical l ν c x)} :=
  volumeBound Through2500.completed Alignment.verified m

#print axioms physical
#print axioms exampleOrbit
#print axioms volume

end SJSUNative.Region2500
end
