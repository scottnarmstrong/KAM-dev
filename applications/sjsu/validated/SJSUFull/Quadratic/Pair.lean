/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Cubic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The symmetric bilinear version of half the gravitational Hessian. -/

public section
noncomputable section
namespace SJSUQuadratic.Gravity
open SJSUAnalysis.Edge
variable {d : ℕ}

@[expose] def pair (κ : ℝ) (x u v : Vec d) : Vec d :=
  fun i ↦ (κ/len x^7)/2 * ((15*dot x u*dot x v-3*sqLen x*dot u v)*x i -
    3*sqLen x*(dot x u*v i + dot x v*u i))

theorem dot_flip (u v : Vec d) : dot u v = dot v u := by
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem dot_sum (x u v : Vec d) : dot x (u+v) = dot x u + dot x v := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem dot_scale (x u : Vec d) (r : ℝ) : dot x (r • u) = r * dot x u := by
  simp only [dot,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem diagonal (κ : ℝ) (x u : Vec d) : pair κ x u u = (1/2:ℝ) • hess κ x u := by
  have he : dot u u = sqLen u := by simp only [dot,sqLen,sq]
  ext i
  simp only [pair,hess,T,he,Pi.smul_apply,smul_eq_mul]
  ring

theorem flip (κ : ℝ) (x u v : Vec d) : pair κ x u v = pair κ x v u := by
  ext i
  rw [pair,pair,dot_flip u v]
  ring

theorem right_add (κ : ℝ) (x u v w : Vec d) :
    pair κ x u (v+w) = pair κ x u v + pair κ x u w := by
  ext i
  simp only [pair,dot_sum,Pi.add_apply]
  ring

theorem left_add (κ : ℝ) (x u v w : Vec d) :
    pair κ x (u+v) w = pair κ x u w + pair κ x v w := by
  rw [flip, right_add, flip κ x w u, flip κ x w v]

theorem right_scale (κ : ℝ) (x u v : Vec d) (r : ℝ) :
    pair κ x u (r • v) = r • pair κ x u v := by
  ext i
  simp only [pair,dot_scale,Pi.smul_apply,smul_eq_mul]
  ring

theorem left_scale (κ : ℝ) (x u v : Vec d) (r : ℝ) :
    pair κ x (r • u) v = r • pair κ x u v := by
  rw [flip,right_scale,flip κ x v u]

theorem polar (κ : ℝ) (x u v : Vec d) :
    (4:ℝ) • pair κ x u v = pair κ x (u+v) (u+v) - pair κ x (u-v) (u-v) := by
  rw [sub_eq_add_neg u v, show -v = (-1:ℝ) • v by simp]
  simp only [left_add,right_add,left_scale,right_scale,flip κ x v u]
  module

end SJSUQuadratic.Gravity
end
