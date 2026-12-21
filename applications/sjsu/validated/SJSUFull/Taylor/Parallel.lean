/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Taylor.Analysis
public import SJSUFull.Taylor.Proposals
public import SJSUFull.Replay.RestartResult

/-!
Assembly of independent blocks. The same function f supplies the terminal
checkpoint of one shard and the initial checkpoint of the next. All
conclusions are conditional on the specified finite Boolean equalities.
-/

public section
noncomputable section
namespace SJSUTaylor
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge
open SJSUReplay.Method

@[expose] def CheckedRange (rev : Bool) (f : Nat → Tick) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → checkBlock rev i f = true

variable {rev : Bool} {x y : Nat → Tick} {k n p q : Nat}

theorem checked (h : checkRange rev k n x = true) : CheckedRange rev x k (k+n) := by
  rw [checkRange,List.all_eq_true] at h
  intro i hi hj
  obtain ⟨j,rfl⟩ : ∃ j, i = k+j := ⟨i-k,by omega⟩
  exact h j (List.mem_range.mpr (by omega))

theorem isolated (h : checkBlock rev k x = true) : CheckedRange rev x k (k+1) := by
  intro i hi hj
  rwa [show i = k by omega]

theorem CheckedRange.append (h : CheckedRange rev x k p) (g : CheckedRange rev x p q) :
    CheckedRange rev x k q := by
  intro i hi hj
  by_cases e : i < p
  · exact h i hi e
  exact g i (by omega) hj

theorem assembled (h : CheckedRange false x 0 n) (g : CheckedRange true y 0 n) :
    algorithm.Accepted x y n :=
  ⟨fun i hi => h i (Nat.zero_le i) hi,fun i hi => g i (Nat.zero_le i) hi⟩

theorem parallel_exact (hp : 0 < n) (hn : n ≤ 400)
    (h : CheckedRange false x 0 n) (g : CheckedRange true y 0 n) :
    Result (2500*n) (fromPhysical l ν c center) :=
  (assembled h g).exactOrbit hp hn

theorem parallel_physical (hp : 0 < n) (hn : n ≤ 400)
    (h : CheckedRange false x 0 n) (g : CheckedRange true y 0 n)
    {z : Canonical.Phase 2} (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :
    Result (2500*n) z :=
  (assembled h g).physical_bound hp hn hx

theorem parallel_box (hp : 0 < n) (hn : n ≤ 400)
    (h : CheckedRange false x 0 n) (g : CheckedRange true y 0 n)
    {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ 7/10^24) :
    Result (2500*n) z :=
  (assembled h g).canonical_bound hp hn hx

theorem parallel_million (h : CheckedRange false x 0 400) (g : CheckedRange true y 0 400) :
    FullMillion (fromPhysical l ν c center) :=
  (assembled h g).million

end SJSUTaylor
end
