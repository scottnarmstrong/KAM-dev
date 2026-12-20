/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Glue solutions on closed intervals. Derivatives at a shared endpoint
agree because the two solutions have the same position and velocity.
-/

public section
noncomputable section
namespace SJSUAnalysis

open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E → E} {x₀ : E × E}
variable {x y : ℝ → E × E} {a b c T : ℝ}

/-- Dynamics on a closed interval with one-sided derivatives at its ends. -/
@[expose] def Follows (A : E → E) (x : ℝ → E × E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt x (field A t (x t)) (Icc a b) t

/-- Both pieces are evaluated in the original time coordinate. -/
@[expose] def glue (b : ℝ) (x y : ℝ → E × E) (t : ℝ) :=
  if t ≤ b then x t else y t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_left (x y : ℝ → E × E) (b : ℝ) {t : ℝ} (ht : t ≤ b) :
    glue b x y t = x t := ite_eq_left ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_right (h : x b = y b) {t : ℝ} (ht : b ≤ t) :
    glue b x y t = y t := by
  rcases ht.eq_or_lt with rfl | lt
  · exact (glue_left _ _ _ le_rfl).trans h
  · exact ite_eq_right lt.not_ge

theorem Follows.glue (hx : Follows A x a b) (hy : Follows A y b c)
    (hab : a ≤ b) (hbc : b ≤ c) (h : x b = y b) :
    Follows A (SJSUAnalysis.glue b x y) a c := by
  let z := SJSUAnalysis.glue b x y
  have hL : Follows A z a b := by
    intro t ht
    rw [show z t = x t from glue_left _ _ _ ht.2]
    exact (hx t ht).congr_of_mem (fun _ hs ↦ glue_left _ _ _ hs.2) ht
  have hR : Follows A z b c := by
    intro t ht
    rw [show z t = y t from glue_right h ht.1]
    exact (hy t ht).congr_of_mem (fun _ hs ↦ glue_right h hs.1) ht
  intro t ht
  rcases lt_trichotomy t b with lt | rfl | gt
  · apply (hL t ⟨ht.1, lt.le⟩).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio b, Iio_mem_nhds lt, fun _ hs ↦ ⟨hs.2.1, le_of_lt hs.1⟩⟩
  · have u := (hL t ⟨hab,le_rfl⟩).union (hR t ⟨le_rfl,hbc⟩)
    rw [Icc_union_Icc_eq_Icc hab hbc] at u
    exact u
  · apply (hR t ⟨gt.le, ht.2⟩).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi b, Ioi_mem_nhds gt, fun _ hs ↦ ⟨le_of_lt hs.1, hs.2.2⟩⟩

theorem Follows.restrict (hx : Follows A x a c) (hbc : b ≤ c) :
    Follows A x a b := by
  intro t ht
  have sub : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  exact (hx t (sub ht)).mono sub

theorem Solves.translate (hy : Solves (field A) x₀ y) (T : ℝ) :
    Follows A (fun t ↦ y (t - T)) T (T + 1/4) := by
  intro t ht
  have maps : MapsTo (fun s ↦ s - T) (Icc T (T+1/4)) window := by
    intro s hs
    exact ⟨sub_nonneg.mpr hs.1, sub_le_iff_le_add'.mpr hs.2⟩
  have hu := (hy.2 _ (maps ht)).scomp t
    ((hasDerivAt_id' t).sub_const T).hasDerivWithinAt maps
  rw [one_smul] at hu
  exact hu

theorem Follows.last (hx : Follows A x 0 (T + 1/4)) (hT : 0 ≤ T) :
    Solves (field A) (x T) (fun s ↦ x (T+s)) := by
  refine ⟨by simp only [add_zero], ?_⟩
  intro s hs
  have maps : MapsTo (fun t ↦ T+t) window (Icc 0 (T+1/4)) :=
    fun t ht ↦ ⟨add_nonneg hT ht.1, add_le_add_right ht.2 _⟩
  have hu := (hx _ (maps hs)).scomp s
    ((hasDerivAt_id' s).const_add T).hasDerivWithinAt maps
  rw [one_smul] at hu
  exact hu

theorem baseCurve (A : E → E) (x₀ : E × E) :
    ∃ x, x 0 = x₀ ∧ Follows A x 0 0 := by
  let y (t : ℝ) := x₀ + t • field A 0 x₀
  have h0 : y 0 = x₀ := by simp [y]
  refine ⟨y,h0,?_⟩
  intro t ht
  obtain rfl : t = 0 := le_antisymm ht.2 ht.1
  rw [h0]
  have h := (((hasDerivAt_id' (0:ℝ)).smul_const (field A 0 x₀)).const_add x₀)
  rw [one_smul] at h
  exact h.hasDerivWithinAt

end SJSUAnalysis
end
