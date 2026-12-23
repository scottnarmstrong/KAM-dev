/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Arc
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# An inverse test and a change of basis at a saved vertex

A candidate for the inverse of the next frame serves two purposes. Its
residual proves that the new frame is invertible. Multiplication by the
old frame gives a direct bound on the new coordinates at the same state.
-/

@[expose] public section
noncomputable section
namespace SS9
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A tested left inverse with an explicit bound on the defect. -/
structure InverseCheck (F P : E →ₗ[ℝ] E) (d : ℝ) : Prop where
  small : d < 1
  residual : ∀ x, ‖x - P (F x)‖ ≤ d * ‖x‖

namespace InverseCheck
variable {F P : E →ₗ[ℝ] E} {d c : ℝ} (h : InverseCheck F P d)
include h

theorem lower_bound (x : E) : ‖x‖ * (1-d) ≤ ‖P (F x)‖ := by
  linarith only [norm_le_norm_sub_add x (P (F x)), h.residual x]

theorem injective : Function.Injective F := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro x hx
  have h₀ := h.lower_bound x
  rw [hx, map_zero, norm_zero] at h₀
  by_contra hn
  exact (not_lt.mpr h₀) (mul_pos (norm_pos_iff.mpr hn) (sub_pos.mpr h.small))

theorem bijective [FiniteDimensional ℝ E] : Function.Bijective F :=
  ⟨h.injective, LinearMap.surjective_of_injective h.injective⟩

/-- This estimate uses the tested product with the right hand side. -/
theorem of_image {x y : E} (hy : F x = y) {b : ℝ} (hp : ‖P y‖ ≤ c * b) :
    ‖x‖ ≤ c / (1-d) * b := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h.small)]
  exact (h.lower_bound x).trans (hy ▸ hp : ‖P (F x)‖ ≤ c * b)

theorem inverse_bound [FiniteDimensional ℝ E] (hp : ∀ y, ‖P y‖ ≤ c * ‖y‖) (y : E) :
    ‖(LinearEquiv.ofBijective F h.bijective).symm y‖ ≤ c / (1-d) * ‖y‖ :=
  h.of_image ((LinearEquiv.ofBijective F h.bijective).apply_symm_apply y) (hp y)

end InverseCheck

/-- Account for the exact discrepancy between a truncated matrix and a frame. -/
theorem inverseCheck_of_truncation {F T P : E →ₗ[ℝ] E} {e c δ : ℝ}
    (hc : 0 ≤ c) (small : e + c * δ < 1)
    (test : ∀ x, ‖x - P (T x)‖ ≤ e * ‖x‖)
    (left : ∀ x, ‖P x‖ ≤ c * ‖x‖)
    (error : ∀ x, ‖T x - F x‖ ≤ δ * ‖x‖) :
    InverseCheck F P (e + c * δ) := by
  refine ⟨small, fun x ↦ ?_⟩
  have h₁ := (left _).trans (mul_le_mul_of_nonneg_left (error x) hc)
  rw [map_sub] at h₁
  rw [add_mul, mul_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub x (P (T x)) (P (F x))).trans
    (add_le_add (test x) h₁)

namespace Vertex
variable {p : Budget} {P F : (E × E) →ₗ[ℝ] (E × E)} {d c : ℝ}

/-- Build the invertible vertex used by the dynamical comparison. -/
def ofCheck [FiniteDimensional ℝ (E × E)] (s : E × E) (h : InverseCheck F P d) : Vertex E :=
  ⟨s, LinearEquiv.ofBijective F h.bijective⟩

theorem bounded_of_check [FiniteDimensional ℝ (E × E)] (s : E × E)
    (h : InverseCheck F P d) (forward : ∀ x, ‖F x‖ ≤ p.B * ‖x‖)
    (left : ∀ x, ‖P x‖ ≤ c * ‖x‖) (hc : c / (1-d) ≤ p.C) :
    (ofCheck s h).Bounded p :=
  ⟨forward, fun x ↦ (h.inverse_bound left x).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩

/-- Transport the old coordinates at a join. Both vertices have the same center. -/
theorem change_bound (v w : Vertex E) (hs : v.center = w.center)
    (check : InverseCheck w.frame.toLinearMap P d)
    (prod : ∀ u, ‖P (v.frame u)‖ ≤ c * ‖u‖) (x : E × E) :
    ‖w.coeff x‖ ≤ c / (1-d) * ‖v.coeff x‖ := by
  have same : w.frame (w.coeff x) = v.frame (v.coeff x) := by
    rw [w.reconstruct, v.reconstruct, hs]
  exact check.of_image same (prod _)

end Vertex
end SS9
end
end
