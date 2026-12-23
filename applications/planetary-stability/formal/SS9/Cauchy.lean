/-
Copyright (c) 2026. All rights reserved.
Adapted from the SJSU local existence argument.
-/
module
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An initial value problem in a ball

After dividing the discrepancy in velocity by three, the field is small on
the entire ball. A first-exit estimate puts every solution in that ball.
-/

@[expose] public section
noncomputable section
namespace SS9
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial value and right-hand side on a closed forward interval. -/
def Solves (f : ℝ → E → E) (x₀ : E) (h : ℝ) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Icc 0 h, HasDerivWithinAt x (f t (x t)) (Icc 0 h) t

variable {f : ℝ → E → E} {x₀ : E} {x y : ℝ → E} {h : ℝ}

theorem Solves.continuous (hx : Solves f x₀ h x) : ContinuousOn x (Icc 0 h) :=
  fun _ ht ↦ (hx.2 _ ht).continuousWithinAt

theorem Solves.right (hx : Solves f x₀ h x) (t : ℝ) (ht : t ∈ Ico 0 h) :
    HasDerivWithinAt x (f t (x t)) (Ici t) t :=
  (hx.2 _ (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Every solution stays inside the same ball. -/
theorem Solves.enclosed (hx : Solves f x₀ h x) (hh : h ≤ 1/4) (h₀ : ‖x₀‖ ≤ 1/10000)
    (hsize : ∀ t ∈ Icc 0 h, ∀ z, ‖z‖ ≤ 1/1000 → ‖f t z‖ ≤ 3/1000)
    {t : ℝ} (ht : t ∈ Icc 0 h) : ‖x t‖ ≤ 1/1000 := by
  let B (s : ℝ) := 1/10000 + (31/10000)*s
  have b (s : ℝ) (hs : s ∈ Icc 0 h) : B s ≤ 1/1000 := by
    dsimp only [B]
    linarith only [hs.2, hh]
  have init : ‖x 0‖ ≤ B 0 := by simpa [B, hx.1] using h₀
  have der (s : ℝ) : HasDerivAt B (31/10000) s := by
    simpa [B] using (((hasDerivAt_id' s).const_mul ((31:ℝ)/10000)).const_add (1/10000))
  apply le_trans _ (b t ht)
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (f' := fun s ↦ f s (x s)) (B' := fun _ ↦ 31/10000) hx.continuous hx.right init der ?_ ht
  intro s hs he
  have hs' := Ico_subset_Icc_self hs
  exact lt_of_le_of_lt (hsize s hs' (x s) (he.le.trans (b s hs'))) (by norm_num)

theorem Solves.unique (hx : Solves f x₀ h x) (hy : Solves f x₀ h y)
    (hh : h ≤ 1/4) (h₀ : ‖x₀‖ ≤ 1/10000)
    (hlip : ∀ t ∈ Icc 0 h, LipschitzOnWith 3 (f t) (closedBall 0 (1/1000)))
    (hsize : ∀ t ∈ Icc 0 h, ∀ z, ‖z‖ ≤ 1/1000 → ‖f t z‖ ≤ 3/1000) :
    EqOn x y (Icc 0 h) := by
  apply ODE_solution_unique_of_mem_Icc_right
    (s := fun _ ↦ closedBall 0 (1/1000)) (K := 3)
    (fun s hs ↦ hlip s (Ico_subset_Icc_self hs)) hx.continuous hx.right _
    hy.continuous hy.right _ (hx.1.trans hy.1.symm)
  · intro s hs
    simpa only [mem_closedBall, dist_zero_right] using
      hx.enclosed hh h₀ hsize (Ico_subset_Icc_self hs)
  · intro s hs
    simpa only [mem_closedBall, dist_zero_right] using
      hy.enclosed hh h₀ hsize (Ico_subset_Icc_self hs)

theorem exists_solution [CompleteSpace E] (hh : h ∈ Icc (1/8 : ℝ) (1/4))
    (h₀ : ‖x₀‖ ≤ 1/10000)
    (hlip : ∀ t ∈ Icc 0 h, LipschitzOnWith 3 (f t) (closedBall 0 (1/1000)))
    (hcont : ∀ z, ‖z‖ ≤ 1/1000 → ContinuousOn (fun t ↦ f t z) (Icc 0 h))
    (hsize : ∀ t ∈ Icc 0 h, ∀ z, ‖z‖ ≤ 1/1000 → ‖f t z‖ ≤ 3/1000) :
    ∃ x, Solves f x₀ h x := by
  have hpos : 0 ≤ h := le_trans (by norm_num) hh.1
  let t₀ : Icc (0:ℝ) h := ⟨0, le_rfl, hpos⟩
  have hp : IsPicardLindelof f t₀ 0 (1/1000) (1/10000) (3/1000) 3 := by
    constructor
    · norm_num
      exact fun t ht hu ↦ hlip t ⟨ht, hu⟩
    · intro z hz
      apply hcont
      simpa using hz
    · intro t ht z hz
      norm_num
      exact hsize t ht z (by simpa using hz)
    · norm_num [t₀, max_eq_left hpos]
      linarith only [hh.2]
  obtain ⟨x, hx, de⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := x₀)
    (by simpa using h₀)
  exact ⟨x, hx, de⟩

end SS9
end
end
