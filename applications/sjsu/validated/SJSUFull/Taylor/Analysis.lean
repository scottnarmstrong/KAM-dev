/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Taylor.Closed
public import SJSUFull.Replay.PrefixResult

/-!
Theorems using just the ordinary axioms. The two Boolean assumptions are
the only calls that an experimental native proof has to discharge.
-/

public section
noncomputable section
namespace SJSUTaylor
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUReplay.Method

variable {n : Nat}

theorem passes (h : verify false n = true) (g : verify true n = true) :
    algorithm.Prefix false n (origin false) ∧ algorithm.Prefix true n (origin true) :=
  ⟨prefix_run h,prefix_run g⟩

theorem physical_bound (hpos : 0 < n) (hn : n ≤ 4000000)
    (h : verify false n = true) (g : verify true n = true)
    {z : Canonical.Phase 2} (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :
    Result (years n) z :=
  physical hpos hn (passes h g).1 (passes h g).2 hx

theorem centered (hpos : 0 < n) (hn : n ≤ 4000000)
    (h : verify false n = true) (g : verify true n = true) :
    Result (years n) (fromPhysical l ν c center) :=
  exactOrbit hpos hn (passes h g).1 (passes h g).2

theorem in_box (hpos : 0 < n) (hn : n ≤ 4000000)
    (h : verify false n = true) (g : verify true n = true)
    {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ 7/10^24) :
    Result (years n) z :=
  canonical hpos hn (passes h g).1 (passes h g).2 hx

theorem million_target (h : verifyBoth 4000000 = true) :
    FullMillion (fromPhysical l ν c center) := by
  rw [verifyBoth, Bool.and_eq_true] at h
  exact million (mth := algorithm) (x := origin false) (y := origin true) h.1 h.2

end SJSUTaylor
end
