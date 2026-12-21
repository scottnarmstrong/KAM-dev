/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Schedule.Range
public import SJSUFull.Columns.Acceptance

/-!
Translate the successful check to the common statement on the two trajectories.
The plan and both input strings are arbitrary.
-/

public section
noncomputable section
namespace SJSUSchedule
open SJSUTaylor SJSUReplay.Method
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge

variable {p : Plan} {rev : Bool} {x y : String} {k n : Nat}

theorem one {m : Mode} {f : Nat → Tick} (h : run m rev k f = true) :
    SJSUFlex.Checked observe rev f k (k+1) := by
  cases m with
  | fixed => exact SJSUFlex.standard h
  | adaptive => exact SJSUFlex.adaptive h
  | columns => exact SJSUColumns.isolated h

theorem checked (h : part p rev n x = true) :
    SJSUFlex.Checked observe rev (checkpoint x) 0 n := by
  intro l hl hn
  have yes := range_iff.mpr h l hl hn
  exact one (m := p rev l) (f := checkpoint x) (rev := rev) (k := l) yes l le_rfl (by omega)

theorem both (h : passes p n x y = true) :
    0 < n ∧ n ≤ 400 ∧ SJSUFlex.Both (checkpoint x) (checkpoint y) n := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,checked h.1.2,checked h.2⟩

theorem exactOrbit (h : passes p n x y = true) :
    Result (2500*n) (fromPhysical l ν c center) :=
  (both h).2.2.exactOrbit (both h).1 (both h).2.1

theorem physical (h : passes p n x y = true) {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :
    Result (2500*n) z :=
  (both h).2.2.physical_bound (both h).1 (both h).2.1 hx

theorem canonical (h : passes p n x y = true) {z : Canonical.Phase 2}
    (hx : ‖z-anchor‖ ≤ 7/10^24) :
    Result (2500*n) z :=
  (both h).2.2.canonical_bound (both h).1 (both h).2.1 hx

theorem million (h : passes p 400 x y = true) :
    FullMillion (fromPhysical l ν c center) :=
  (both h).2.2.million

end SJSUSchedule
end
