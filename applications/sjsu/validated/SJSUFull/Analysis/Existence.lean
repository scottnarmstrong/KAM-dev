/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.SecondOrder
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Existence and uniqueness for one step of the error equation.
The comparison with a strictly increasing affine function forces
any competing solution into the same local ball.
-/

public section
noncomputable section
namespace SJSUAnalysis

open Set Metric
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial value and the differential equation on a closed interval. -/
@[expose] def Solves (f : ℝ → E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ window, HasDerivWithinAt x (f t (x t)) window t

variable {f : ℝ → E → E} {x₀ : E} {x y : ℝ → E}

theorem Solves.cont (hx : Solves f x₀ x) : ContinuousOn x window :=
  fun _ ht ↦ (hx.2 _ ht).continuousWithinAt

theorem Solves.right (hx : Solves f x₀ x) (t : ℝ) (ht : t ∈ Ico 0 (1/4)) :
    HasDerivWithinAt x (f t (x t)) (Ici t) t :=
  (hx.2 _ (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- No separate assumption that a solution stays in the ball is required. -/
theorem Solves.enclosed (hx : Solves f x₀ x) (h0 : ‖x₀‖ ≤ 1/1000)
    (hsize : ∀ t ∈ window, ∀ z, ‖z‖ ≤ 1/100 → ‖f t z‖ ≤ 3/100)
    {t : ℝ} (ht : t ∈ window) : ‖x t‖ ≤ 1/100 := by
  let B (s : ℝ) := 1/1000 + (1/32)*s
  have b (s : ℝ) (hs : s ∈ window) : B s ≤ 1/100 := by
    dsimp only [B]
    linarith only [hs.2]
  have init : ‖x 0‖ ≤ B 0 := by simpa [B, hx.1] using h0
  have der (s : ℝ) : HasDerivAt B (1/32) s := by
    simpa [B] using (((hasDerivAt_id' s).const_mul ((1:ℝ)/32)).const_add (1/1000))
  apply le_trans _ (b t ht)
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (f' := fun s ↦ f s (x s)) (B' := fun _ ↦ 1/32) hx.cont hx.right init der ?_ ht
  intro s hs he
  have h := Ico_subset_Icc_self hs
  exact lt_of_le_of_lt (hsize s h (x s) (he.le.trans (b s h))) (by norm_num)

/-- A local Lipschitz bound and a uniform bound on the residual vector field
give uniqueness among all solutions on the quarter-year interval. -/
theorem Solves.unique (hx : Solves f x₀ x) (hy : Solves f x₀ y) (h0 : ‖x₀‖ ≤ 1/1000)
    (hlip : ∀ t ∈ window, LipschitzOnWith 2 (f t) (closedBall 0 (1/100)))
    (hsize : ∀ t ∈ window, ∀ z, ‖z‖ ≤ 1/100 → ‖f t z‖ ≤ 3/100) :
    EqOn x y window := by
  apply ODE_solution_unique_of_mem_Icc_right
    (s := fun _ ↦ closedBall 0 (1/100)) (K := 2)
    (fun s hs ↦ hlip s (Ico_subset_Icc_self hs)) hx.cont hx.right _ hy.cont hy.right _
    (hx.1.trans hy.1.symm)
  · intro s hs
    simpa only [mem_closedBall, dist_zero_right] using
      hx.enclosed h0 hsize (Ico_subset_Icc_self hs)
  · intro s hs
    simpa only [mem_closedBall, dist_zero_right] using
      hy.enclosed h0 hsize (Ico_subset_Icc_self hs)

theorem existsSolution [CompleteSpace E] (h0 : ‖x₀‖ ≤ 1/1000)
    (hlip : ∀ t ∈ window, LipschitzOnWith 2 (f t) (closedBall 0 (1/100)))
    (hcont : ∀ z, ‖z‖ ≤ 1/100 → ContinuousOn (fun t ↦ f t z) window)
    (hsize : ∀ t ∈ window, ∀ z, ‖z‖ ≤ 1/100 → ‖f t z‖ ≤ 3/100) :
    ∃ x, Solves f x₀ x := by
  let t₀ : Icc (0:ℝ) (1/4) := ⟨0, atStart⟩
  have hp : IsPicardLindelof f t₀ 0 (1/100) (1/1000) (3/100) 2 := by
    constructor
    · norm_num
      exact fun t ht hu ↦ hlip t ⟨ht, hu⟩
    · intro z hz
      apply hcont
      simpa using hz
    · intro t ht z hz
      norm_num
      exact hsize t ht z (by simpa using hz)
    · norm_num [t₀]
  obtain ⟨x, hx, de⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := x₀)
    (by simpa using h0)
  exact ⟨x, hx, de⟩

end SJSUAnalysis
end
