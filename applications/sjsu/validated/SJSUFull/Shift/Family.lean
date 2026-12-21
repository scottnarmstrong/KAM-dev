/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Ten
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
For any eligible quarter-year center, the conclusion is the same moving
four-body statement as at the epoch, on the indicated shorter interval.
-/

public section
noncomputable section
namespace SJSUShift
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarRecords PlanarBridge

@[expose] def At (x : ℝ → State 2) (k : ℕ) (z : Phase 2) (r : ℝ) :=
  ‖input l μ ν z - x (years k)‖ ≤ r ∨ ‖input l μ ν z - x (-(years k))‖ ≤ r

@[expose] def Family (T n : ℕ) (r : ℝ) :=
  ∃ x : ℝ → State 2, x 0 = center ∧ Follows (newton (l^2) c) x (-(T:ℝ)) T ∧
    ∀ k, n ≤ k → k+n ≤ 4*T → ∀ z, At x k z r →
      FourBody ν μ z (l*(-(years n))) (l*years n) bands millionFloors

theorem from_windows {T n : ℕ} {r : ℝ} (hn : 0 < n)
    (h : Windows (l^2) c center T n r bands) : Family T n r := by
  obtain ⟨x,ini,dx,_,_,coverage⟩ := h
  refine ⟨x,ini,dx,?_⟩
  intro k a b z hz
  have ht : 0 < years n := by unfold years; positivity
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (coverage k ⟨a,b⟩ _ hz))

theorem family {T n : ℕ} {s r : ℝ} (hn : 0 < n) (hr : physical s = r)
    (h : Windows (l^2) c center T n (physical s) bands) : Family T n r := by
  rw [← hr]
  exact from_windows hn h

namespace Ten
variable {p q : SJSULong.Observed.Record} {ρ : ℝ}
variable (hp : SJSULong.Observed.Sufficient p ρ) (hn : SJSULong.Observed.Sufficient q ρ)
variable (h : SJSULong.Observed.Test p q)
include hp hn h

/-- 32,000,001 choices of positive start and the same number of negative starts.
The times are in model years and the input radius is Cartesian. -/
theorem million :
    ∃ x : ℝ → State 2, x 0 = center ∧ Follows (newton (l^2) c) x (-10000000) 10000000 ∧
      ∀ k, 4000000 ≤ k → k ≤ 36000000 → ∀ z, At x k z (2/10^25) → FullMillion z := by
  have fam : Family 10000000 4000000 (2/10^25) :=
    family (by decide) (by norm_num [physical]) (both hp hn h)
  obtain ⟨x,ini,dx,every⟩ := fam
  refine ⟨x,ini,by simpa only [Nat.cast_ofNat] using dx,?_⟩
  intro k a b z hz
  have res := every k a (by omega) z hz
  rw [show years 4000000 = 1000000 by norm_num [years]] at res
  exact res

end Ten
end SJSUShift
end
