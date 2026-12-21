/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A reversed step starts in the frame computed at the old endpoint.
Recover its inverse bound from the nearby vertex by a finite-dimensional
lower bound. No numerical inverse is required at the new point.
-/

public section
noncomputable section
namespace SJSUShift
open SJSUAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {v p : Vertex E} {B C U V r s : ℝ} {x : E × E}

structure Near (p v : Vertex E) (U V : ℝ) : Prop where
  center : ‖p.center - v.center‖ ≤ U
  frame : ∀ w, ‖p.frame w - v.frame w‖ ≤ V*‖w‖

theorem mirror_control (h : Controlled v B C) : Controlled (mirror v) B C := by
  refine ⟨h.B_nonneg,h.C_nonneg,?_,?_⟩
  · intro w
    change ‖flip (v.frame w)‖ ≤ _
    rw [flip_norm]
    exact h.bound w
  · intro z
    obtain ⟨w,hw,hb⟩ := h.solve (flip z)
    refine ⟨w,?_,by rwa [flip_norm] at hb⟩
    change flip (v.frame w) = _
    rw [hw,SJSUAnalysis.flip_flip]

theorem mirror_inside (h : Inside v x r) : Inside (mirror v) (flip x) r := by
  obtain ⟨w,hw,hh⟩ := h
  refine ⟨w,hw,?_⟩
  change reflect x - reflect v.center = reflect (v.frame w)
  rw [← map_sub,hh]

theorem Near.start (h : Near p v U V) (hp : Controlled p B C) (hv : Inside v x r)
    (hV : 0 ≤ V) (charge : r + C*(U+V*r) ≤ s) : Inside p x s := by
  obtain ⟨w,hw,hh⟩ := hv
  apply hp.recenter hw _ charge
  rw [show x-p.center-p.frame w = (v.center-p.center)+(v.frame w-p.frame w) by
        rw [← hh]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev]
    exact h.center
  · rw [norm_sub_rev]
    exact (h.frame w).trans (mul_le_mul_of_nonneg_left hw hV)

variable [FiniteDimensional ℝ E]

theorem lower (h : Controlled v B C) (w : E × E) : ‖w‖ ≤ C*‖v.frame w‖ := by
  have sur : Function.Surjective v.frame.toLinearMap := by
    intro x
    obtain ⟨y,e,_⟩ := h.solve x
    exact ⟨y,e⟩
  obtain ⟨y,e,hb⟩ := h.solve (v.frame w)
  rwa [show y = w from (LinearMap.injective_iff_surjective.mpr sur) e] at hb

theorem Near.control (h : Near p v U V) (hv : Controlled v B C)
    (hV : V ≤ 1/100) (hc : C*V ≤ 1/101) :
    Controlled p (B+1/100) (101/100*C) := by
  have lower' (w : E × E) : ‖w‖ ≤ 101/100*C * ‖p.frame w‖ := by
    have h1 := (norm_le_norm_sub_add (v.frame w) (p.frame w))
    rw [norm_sub_rev] at h1
    have h2 := (lower hv w).trans (mul_le_mul_of_nonneg_left
      (h1.trans (add_le_add_left (h.frame w) _)) hv.C_nonneg)
    linarith only [h2,mul_le_mul_of_nonneg_right hc (norm_nonneg w)]
  refine ⟨add_nonneg hv.B_nonneg (by norm_num),mul_nonneg (by norm_num) hv.C_nonneg,?_,?_⟩
  · intro w
    have hw := (norm_le_norm_sub_add (p.frame w) (v.frame w)).trans
      (add_le_add (h.frame w) (hv.bound w))
    linarith only [hw,mul_le_mul_of_nonneg_right hV (norm_nonneg w)]
  · have inj : Function.Injective p.frame.toLinearMap := by
      intro a b hab
      have hh : p.frame a = p.frame b := hab
      have h0 := lower' (a-b)
      rw [map_sub,hh,sub_self,norm_zero,mul_zero] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    intro z
    obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective inj z
    have eq : p.frame w = z := hw
    exact ⟨w,eq,by rw [← eq]; exact lower' w⟩

end SJSUShift
end
