/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.RestartStable
public import SJSUFull.Replay.PrefixResult
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Physical conclusions for independent blocks. The last join in each block
admits the extra displacement recorded in Checkpoints and bounded in Charges.
-/

public section
noncomputable section
namespace SJSUReplay.Method
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital

variable {α : Type} {mth : Method α} {x y : Nat → α} {n : Nat}

structure Accepted (mth : Method α) (x y : Nat → α) (n : Nat) : Prop where
  forward : ∀ k, k < n → mth.block false k (x k) (x (k+1)) = true
  backward : ∀ k, k < n → mth.block true k (y k) (y (k+1)) = true

theorem accepted (p : mth.blocksPass false x n = true) (q : mth.blocksPass true y n = true) :
    mth.Accepted x y n := by
  rw [blocksPass,List.all_eq_true] at p q
  exact ⟨fun i hi => p i (List.mem_range.mpr hi),fun i hi => q i (List.mem_range.mpr hi)⟩

namespace Accepted
variable (h : mth.Accepted x y n)
include h

theorem physical_bound (hp : 0 < n) (hn : n ≤ 400)
    {z : Canonical.Phase 2} (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :
    Result (2500*n) z := by
  have p := of_blocks hp h.forward
  have q := of_blocks hp h.backward
  have ht : 0 < years (10000*n) := by unfold years; positivity
  rw [show (2500 : ℝ)*n = years (10000*n) by norm_num [years]; ring]
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (Restarted.stability p q (by omega) (by omega) hx))

theorem exactOrbit (hp : 0 < n) (hn : n ≤ 400) :
    Result (2500*n) (fromPhysical l ν c center) := by
  apply h.physical_bound hp hn
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

theorem canonical_bound (hp : 0 < n) (hn : n ≤ 400)
    {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ 7/10^24) :
    Result (2500*n) z :=
  h.physical_bound hp hn (canonical_box hx)

omit h in
theorem million (all : mth.Accepted x y 400) :
    FullMillion (fromPhysical l ν c center) := by
  have hh := all.exactOrbit (by decide) le_rfl
  rwa [show (2500:ℝ)*(↑(400 : Nat)) = 1000000 by norm_num] at hh

end Accepted
end SJSUReplay.Method
end
