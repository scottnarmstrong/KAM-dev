/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Reserve.Design
public import SJSUFull.Reserve.Relax
public import SJSUFull.Feed.Result
import Mathlib.Tactic.NormNum

/-!
Two-sided statements at the actual checked duration. The numerical premise
for one billion years in each direction requires four billion steps per side.
-/
public section
noncomputable section
namespace SJSUFeed
open SJSUReplay SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital SJSUAnalysis.Canonical

theorem tighterRegion {n : Nat} (h : Both (long Giga.billion) n) (hn : n ≤ 4000000000) :
    Region n (1/10^31) :=
  longRegion Giga.fitsBillionTight h hn

theorem reserveRegion {n : Nat} (h : Both (long Giga.reserve) n) (hn : n ≤ 4000000000) :
    Region n (1/10^32) :=
  longRegion Giga.fitsReserve h hn

theorem reserveBillionYears {z : Canonical.Phase 2}
    (h : Both (long Giga.reserve) 4000000000)
    (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ 1/10^32) :
    FourBody ν μ z (l*(-1000000000)) (l*1000000000) bands millionFloors := by
  have p := reserveRegion h le_rfl z hx
  rwa [show years 4000000000 = 1000000000 by norm_num [years]] at p

end SJSUFeed
end
