/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Transport
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
Verified approximate inverses and the passage between neighboring frames.
The input to each solve is the small *defect*, not the full displacement.
-/

public section
noncomputable section
namespace SJSUAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A left inverse residual in finite dimension gives right solvability
with a norm bound. P may have been produced by any algorithm. -/
theorem solveOfResidual [FiniteDimensional ℝ E] {F P : E →L[ℝ] E} {C p e : ℝ}
    (hP : ∀ z, ‖P z‖ ≤ p * ‖z‖) (hdef : ∀ z, ‖z - P (F z)‖ ≤ e * ‖z‖)
    (he : e < 1) (hpe : p ≤ (1-e)*C) :
    ∀ x, ∃ z, F z = x ∧ ‖z‖ ≤ C * ‖x‖ := by
  have lower (z : E) : ‖z‖ ≤ C * ‖F z‖ := by
    have h := (norm_le_norm_sub_add z (P (F z))).trans (add_le_add (hdef z) (hP _))
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    linarith only [h, mul_le_mul_of_nonneg_right hpe (norm_nonneg (F z))]
  have hinj : Function.Injective F.toLinearMap := by
    intro x y heq
    have heq' : F x = F y := heq
    have hu := lower (x-y)
    rw [map_sub, heq', sub_self, norm_zero, mul_zero] at hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)
  intro x
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj x
  exact ⟨z, hz, (show F z = x from hz) ▸ lower z⟩

/-- Center and linear coordinates at a single stored endpoint. -/
structure Vertex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  center : E × E
  frame : (E × E) →L[ℝ] (E × E)

/-- Image of a closed ball under the vertex chart. -/
@[expose] def Inside (b : Vertex E) (x : E × E) (r : ℝ) : Prop :=
  ∃ w, ‖w‖ ≤ r ∧ x - b.center = b.frame w

/-- The measured norms at this vertex permit these constants. -/
structure Controlled (v : Vertex E) (B C : ℝ) : Prop where
  B_nonneg : 0 ≤ B
  C_nonneg : 0 ≤ C
  bound : ∀ w, ‖v.frame w‖ ≤ B * ‖w‖
  solve : ∀ x, ∃ w, v.frame w = x ∧ ‖w‖ ≤ C * ‖x‖

variable {b c : Vertex E} {x₀ : E × E} {A : E → E}
variable {ε D Q B C U V r s : ℝ}

theorem Controlled.start (h : Controlled b B C) (h₀ : C * ‖x₀ - b.center‖ ≤ r) :
    Inside b x₀ r := by
  obtain ⟨w, hw, hw'⟩ := h.solve (x₀ - b.center)
  exact ⟨w, hw'.trans h₀, hw.symm⟩

theorem Controlled.enclose (h : Controlled b B C) (hx : Inside b x₀ r) :
    ‖x₀ - b.center‖ ≤ B*r := by
  obtain ⟨w, hw, hw'⟩ := hx
  rw [hw']
  exact (h.bound _).trans (mul_le_mul_of_nonneg_left hw h.B_nonneg)

/-- One connection between a polynomial step and neighboring vertices. -/
structure Joins (j : Jet E) (b c : Vertex E) (U V : ℝ) : Prop where
  start : b.center = j.center 0
  initial : b.frame = j.frame 0
  center : ‖j.center (1/4) - c.center‖ ≤ U
  frame : ∀ w, ‖j.frame (1/4) w - c.frame w‖ ≤ V * ‖w‖
  V_nonneg : 0 ≤ V

/-- Scalar charge for one connection. -/
@[expose] def delta (B C ε D Q U V r : ℝ) : ℝ :=
  C * (4 * forcing B ε D Q r / 15 + U + V*r)

theorem Controlled.recenter {x w : E × E} {e : ℝ} (h : Controlled c B C)
    (hw : ‖w‖ ≤ r) (hd : ‖x - c.center - c.frame w‖ ≤ e) (hs : r + C*e ≤ s) :
    Inside c x s := by
  obtain ⟨d, hg, hn⟩ := h.solve (x - c.center - c.frame w)
  refine ⟨d+w, ?_, ?_⟩
  · have hu := hn.trans (mul_le_mul_of_nonneg_left hd h.C_nonneg)
    exact (norm_add_le _ _).trans (by linarith only [hu, hw, hs])
  · rw [map_add, hg, sub_add_cancel]

theorem Valid.next {j : Jet E} {x : ℝ → E × E} {B' : ℝ}
    (h : Valid j A ε D Q B) (hj : Joins j b c U V) (hc : Controlled c B' C)
    (hb : B*r ≤ 1/1000) (hr : r + delta B C ε D Q U V r ≤ s)
    (h₀ : Inside b x₀ r) (hx : Solves (field A) x₀ x) :
    Inside c (x (1/4)) s := by
  obtain ⟨w, hw, init⟩ := h₀
  rw [hj.start, hj.initial] at init
  have hz := h.displacement hx
  rw [init] at hz
  have ht := h.transported hw hb hz atEnd
  apply hc.recenter hw _ hr
  have hf := (hj.frame w).trans (mul_le_mul_of_nonneg_left hw hj.V_nonneg)
  have he : x (1/4) - c.center - c.frame w =
      ((x (1/4) - j.center (1/4) - j.frame (1/4) w) + (j.center (1/4) - c.center)) +
      (j.frame (1/4) w - c.frame w) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ht hj.center)) hf)

end SJSUAnalysis
end
