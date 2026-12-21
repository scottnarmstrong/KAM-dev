/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Core
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Common upper bounds on the tolerances of the two million-year designs. -/

public section
noncomputable section
namespace SJSUShift.Sparse
open SJSUAnalysis SJSUReplay
variable {d n : ℕ} {a Q : ℝ} {B C U V : ℕ → ℝ}
variable {v : ℕ → SJSUAnalysis.Vertex (Configuration d)}
variable {j : ℕ → SJSUAnalysis.Jet (Configuration d)} {A : Configuration d → Configuration d}

theorem relax
    (hc : ∀ i ≤ n, Controlled (v i) (B i) (C i))
    (hb : ∀ i ≤ n, B i ≤ 6) (hi : ∀ i ≤ n, C i ≤ L)
    (ht : ∀ i < n, Valid (j i) A E a Q (B i)) (ha : a ≤ D)
    (hj : ∀ i < n, Joins (j i) (v i) (v (i+1)) (U i) (V i))
    (hu : ∀ i, U i ≤ state i) (hv : ∀ i, V i ≤ matrix i) :
    Mesh A n v j E D Q L state matrix := by
  refine ⟨fun i h ↦ enlarge (hc i h) (hb _ h) (hi _ h),?_,?_⟩
  · intro i h
    have old := enlarge_valid (ht i h) (hb i h.le)
    exact { old with
      D_nonneg := old.D_nonneg.trans ha
      variation := fun t h w ↦ (old.variation t h w).trans
        (mul_le_mul_of_nonneg_right ha (norm_nonneg w)) }
  · intro i h
    have old := hj i h
    exact ⟨old.start,old.initial,old.center.trans (hu _),
      fun w ↦ (old.frame w).trans (mul_le_mul_of_nonneg_right (hv i) (norm_nonneg w)),
      jumps.frame _⟩

theorem uniform_state (i : ℕ) : (2*(1/2^160) : ℝ) ≤ state i :=
  le_add_of_nonneg_right (fee_nonneg i (by norm_num))

theorem uniform_matrix (i : ℕ) : (36/2^96 : ℝ) ≤ matrix i :=
  le_add_of_nonneg_right (fee_nonneg i (by norm_num))

theorem recorded_matrix (i : ℕ) : allowanceF i ≤ matrix i :=
  add_le_add (by norm_num) le_rfl

end SJSUShift.Sparse
end
