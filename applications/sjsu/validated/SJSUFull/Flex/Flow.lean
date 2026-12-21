/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Flex.Adaptive
public import SJSUFull.Flex.Mixed
public import SJSUFull.Taylor.Parallel

/-!
Interface for combining successful checks made with different choices of
polynomials. The endpoints and the complete row of tests agree in either case.
-/

public section
noncomputable section
namespace SJSUFlex
open SJSUTaylor SJSUReplay SJSUReplay.Method
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge

variable {rev : Bool} {x y : Nat → Tick} {k n p q : Nat}

theorem standard (h : SJSUTaylor.checkBlock rev k x = true) :
    Checked observe rev x k (k+1) :=
  isolated (f := SJSUTaylor.next) h

theorem adaptive (h : Adaptive.checkBlock rev k x = true) :
    Checked observe rev x k (k+1) :=
  isolated (f := Adaptive.next) h

theorem original (h : SJSUTaylor.CheckedRange rev x p q) :
    Checked observe rev x p q := by
  intro i hi hj
  exact ⟨SJSUTaylor.next,h i hi hj⟩

structure Both (x y : Nat → Tick) (n : Nat) : Prop where
  forward : Checked observe false x 0 n
  backward : Checked observe true y 0 n

namespace Both
variable (h : Both x y n)
include h

theorem exactOrbit (hp : 0 < n) (hn : n ≤ 400) :
    Result (2500*n) (fromPhysical l ν c center) := by
  obtain ⟨_,_,a⟩ := assembled hp h.forward h.backward
  exact a.exactOrbit hp hn

theorem physical_bound (hp : 0 < n) (hn : n ≤ 400)
    {z : Canonical.Phase 2} (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :
    Result (2500*n) z := by
  obtain ⟨_,_,a⟩ := assembled hp h.forward h.backward
  exact a.physical_bound hp hn hx

theorem canonical_bound (hp : 0 < n) (hn : n ≤ 400)
    {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ 7/10^24) :
    Result (2500*n) z := by
  obtain ⟨_,_,a⟩ := assembled hp h.forward h.backward
  exact a.canonical_bound hp hn hx

omit h in
theorem million (all : Both x y 400) :
    FullMillion (fromPhysical l ν c center) := by
  obtain ⟨_,_,a⟩ := assembled (by decide) all.forward all.backward
  exact a.million

end Both
end SJSUFlex
end
