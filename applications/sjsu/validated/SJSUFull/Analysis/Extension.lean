/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Glue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
The project requires two-sided derivatives even at the ends of the closed
interval. Tangent lines outside the interval give an extension with exactly
these derivatives. No claim about the ODE outside the interval is needed.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b t : ℝ} {x dx : ℝ → E}

@[expose] def tangentExtension (a b : ℝ) (x dx : ℝ → E) (t : ℝ) :=
  if t < a then x a + (t-a) • dx a else if b < t then x b + (t-b) • dx b else x t

theorem on_segment (ht : t ∈ Icc a b) :
    tangentExtension a b x dx t = x t :=
  by simp only [tangentExtension,ite_eq_right ht.1.not_gt,ite_eq_right ht.2.not_gt]

private theorem affine (p v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p + (s-t) • v) v t := by
  simpa only [one_smul] using! ((((hasDerivAt_id' t).sub_const t).smul_const v).const_add p)

theorem extended_derivative (hab : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt x (dx t) (Icc a b) t)
    (ht : t ∈ Icc a b) : HasDerivAt (tangentExtension a b x dx) (dx t) t := by
  have hc : HasDerivWithinAt (tangentExtension a b x dx) (dx t) (Icc a b) t :=
    (h t ht).congr_of_mem (fun _ hy ↦ on_segment hy) ht
  rcases ht.1.eq_or_lt with he|hl
  · subst t
    have hu : HasDerivWithinAt (tangentExtension a b x dx) (dx a) (Iic a) a := by
      refine (affine (x a) (dx a) a).hasDerivWithinAt.congr_of_mem ?_ (mem_Iic.mpr le_rfl)
      intro s hs
      rcases (mem_Iic.mp hs).eq_or_lt with rfl|hs
      · simp only [on_segment ht,sub_self,zero_smul,add_zero]
      · simp only [tangentExtension,ite_eq_left hs]
    apply (hu.union hc).hasDerivAt
    apply Filter.mem_of_superset (Iic_mem_nhds hab)
    intro s hs
    rcases le_total s a with l|l
    · exact Or.inl l
    · exact Or.inr ⟨l,hs⟩
  rcases ht.2.eq_or_lt with he|hr
  · subst t
    have hu : HasDerivWithinAt (tangentExtension a b x dx) (dx b) (Ici b) b := by
      refine (affine (x b) (dx b) b).hasDerivWithinAt.congr_of_mem ?_ (mem_Ici.mpr le_rfl)
      intro s hs
      rcases (mem_Ici.mp hs).eq_or_lt with rfl|hs
      · simp only [on_segment ht,sub_self,zero_smul,add_zero]
      · simp only [tangentExtension,ite_eq_right (hab.trans hs).not_gt,ite_eq_left hs]
    apply (hc.union hu).hasDerivAt
    apply Filter.mem_of_superset (Ici_mem_nhds hab)
    intro s hs
    rcases le_total s b with l|l
    · exact Or.inl ⟨hs,l⟩
    · exact Or.inr l
  exact hc.hasDerivAt (Icc_mem_nhds hl hr)

theorem Follows.extension {A : E → E} {y : ℝ → E × E}
    (h : Follows A y a b) (hab : a < b) :
    ∃ z, EqOn z y (Icc a b) ∧ ∀ t ∈ Icc a b, HasDerivAt z ((z t).2,A (z t).1) t := by
  let v (s : ℝ) := ((y s).2,A (y s).1)
  refine ⟨tangentExtension a b y v, fun _ ht ↦ on_segment ht,?_⟩
  intro t ht
  rw [on_segment ht]
  exact extended_derivative (dx := v) hab h ht

end SJSUAnalysis
end
