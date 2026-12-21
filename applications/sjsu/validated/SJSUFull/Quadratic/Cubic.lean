/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.ThirdBounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Taylor's formula along the perturbed position. Integrate the third
derivative bound three times on the unit segment.
-/

public section
noncomputable section
namespace SJSUQuadratic.Gravity
open SJSUAnalysis SJSUAnalysis.Edge Set
variable {κ r δ : ℝ} {x u : Vec 2}

theorem expansion (hk : κ ∈ Icc (0:ℝ) 40) (hr : 0 < r)
    (hx : r + 7/4 * δ ≤ len x) (hu : ‖u‖ ≤ δ) :
    ‖gravity κ (x+u) - gravity κ x - jac κ x u - (1/2:ℝ) • hess κ x u‖ ≤
      1920/r^5*‖u‖^3 := by
  have hs (s : ℝ) (a : s ∈ Icc (0:ℝ) 1) : r ≤ len (line x u s) := by
    have hz : ‖(0 : Vec 2)‖ ≤ δ := by rw [norm_zero]; exact (norm_nonneg _).trans hu
    simpa only [add_zero,sub_zero] using segment_lower (by decide : 2 ≤ 3) hx hu hz a
  let c := 11520/r^5*‖u‖^3
  have hb (s : ℝ) (a : s ∈ Ico (0:ℝ) 1) :
      ‖hess κ (line x u s) u - hess κ x u‖ ≤ c*s := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz ↦ (hess_deriv κ x u z (hr.trans_le (hs z hz))).hasDerivWithinAt)
      (fun z hz ↦ third_bound hk hr (hs z (Ico_subset_Icc_self hz)) u)
      s (Ico_subset_Icc_self a)
    simpa only [line,zero_smul,add_zero,sub_zero] using h
  let f (s : ℝ) := jac κ (line x u s) u - jac κ x u - s • hess κ x u
  have df (s : ℝ) (a : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (hess κ (line x u s) u - hess κ x u) s := by
    simpa only [one_smul] using!
      ((jac_deriv κ x u s (hr.trans_le (hs s a))).sub_const (jac κ x u)).sub
        ((hasDerivAt_id' s).smul_const (hess κ x u))
  have dc (s : ℝ) : HasDerivAt (fun z ↦ c/2*z^2) (c*s) s := by
    convert ((hasDerivAt_id' s).pow 2).const_mul (c/2) using 1
    ring
  have h0 : ‖f 0‖ ≤ c/2*0^2 := by simp [f,line]
  have h' (s : ℝ) (a : s ∈ Ico (0:ℝ) 1) : ‖f s‖ ≤ c/2*s^2 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := f) (f' := fun t ↦ hess κ (line x u t) u - hess κ x u)
      (fun t ht ↦ (df t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (df t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      h0 dc hb (Ico_subset_Icc_self a)
  let g (s : ℝ) :=
    gravity κ (line x u s) - gravity κ x - s • jac κ x u - (s^2/2) • hess κ x u
  have dg (s : ℝ) (a : s ∈ Icc (0:ℝ) 1) : HasDerivAt g (f s) s := by
    have hs' : HasDerivAt (fun z ↦ z^2/2) s s := by
      convert ((hasDerivAt_id' s).pow 2).div_const 2 using 1
      ring
    simpa only [one_smul] using!
      (((gravity_deriv κ x u s (hr.trans_le (hs s a))).sub_const (gravity κ x)).sub
        ((hasDerivAt_id' s).smul_const (jac κ x u))).sub (hs'.smul_const (hess κ x u))
  have dc' (s : ℝ) : HasDerivAt (fun z ↦ c/6*z^3) (c/2*s^2) s := by
    convert ((hasDerivAt_id' s).pow 3).const_mul (c/6) using 1
    ring
  have hg : ‖g 0‖ ≤ c/6*0^3 := by simp [g,line]
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := f)
    (fun t ht ↦ (dg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (dg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    hg dc' h' (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  simpa only [g,line,one_smul,one_pow,mul_one] using hh.trans_eq
    (show c/6*1^3 = 1920/r^5*‖u‖^3 by unfold c; ring)

end SJSUQuadratic.Gravity
end
