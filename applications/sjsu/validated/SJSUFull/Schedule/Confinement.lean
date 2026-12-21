/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Schedule.Bridge
public import SJSUFull.Schedule.Input
public import SJSUFull.Kepler.NoCrossing
import Mathlib.Tactic.NormNum

/-!
A single closed Boolean expression suffices for the million-year interval.
The hypotheses below require successful checks. None of these declarations
evaluates a full block.
-/

public section
noncomputable section
namespace SJSUSchedule.Million
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge
open SJSUReplay.Method

theorem of_blocks {n : Nat} (hp : 0 < n) (hn : n ≤ 400)
    (h : ∀ rev, ∀ k < n, block rev k = true) : test n = true :=
  SJSUSchedule.assemble hp hn (fun i _ hi => h false i hi) (fun i _ hi => h true i hi)

theorem iff_blocks : test 400 = true ↔ ∀ rev, ∀ k < 400, block rev k = true := by
  refine ⟨?_,of_blocks (by decide) le_rfl⟩
  intro h rev k hk
  unfold test passes at h
  simp only [Bool.and_eq_true] at h
  cases rev
  · exact range_iff.mpr h.1.2 k (Nat.zero_le k) hk
  · exact range_iff.mpr h.2 k (Nat.zero_le k) hk

theorem initialSpan {n : Nat} (h : test n = true) :
    Result (2500*n) (fromPhysical l ν c center) :=
  SJSUSchedule.exactOrbit (p := measured) (x := forwardData) (y := backwardData) h

theorem exactOrbit (h : test 400 = true) : FullMillion (fromPhysical l ν c center) :=
  SJSUSchedule.million (p := measured) (x := forwardData) (y := backwardData) h

theorem physical (h : test 400 = true) {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) : FullMillion z := by
  have r := SJSUSchedule.physical (p := measured) (n := 400)
    (x := forwardData) (y := backwardData) h hx
  rw [show (2500:ℝ)*(400 : Nat) = 1000000 by norm_num] at r
  exact r

theorem canonical (h : test 400 = true) {z : Canonical.Phase 2}
    (hx : ‖z-anchor‖ ≤ 7/10^24) : FullMillion z := by
  have r := SJSUSchedule.canonical (p := measured) (n := 400)
    (x := forwardData) (y := backwardData) h hx
  rw [show (2500:ℝ)*(400 : Nat) = 1000000 by norm_num] at r
  exact r

theorem noCrossing (h : test 400 = true) {z : Canonical.Phase 2}
    (hz : SJSULP.Cube z (7/10^24)) : SJSULP.NoCrossing z (l*1000000) :=
  SJSULP.noCrossing (canonical h (hz.bound (by norm_num))) (by rw [mul_neg]) le_rfl

end SJSUSchedule.Million
end
