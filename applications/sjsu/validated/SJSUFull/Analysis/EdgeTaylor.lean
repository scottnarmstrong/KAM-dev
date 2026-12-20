/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.EdgeDerivatives
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Straight segments between arbitrary points in the small displacement ball.
The second-order bound integrates the directional estimate twice.
-/
public section
noncomputable section
namespace SJSUAnalysis.Edge
open Set
variable {d : ℕ} {κ r δ : ℝ} {x u v : Vec d}

theorem segment_lower (hd : d ≤ 3) (hx : r + 7/4 * δ ≤ len x)
    (hu : ‖u‖ ≤ δ) (hv : ‖v‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    r ≤ len (line (x+v) (u-v) t) := by
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  have hc : ‖(1-t) • v + t • u‖ ≤ δ := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht0, abs_of_nonneg ht1]
    linarith only [mul_le_mul_of_nonneg_left hu ht0,mul_le_mul_of_nonneg_left hv ht1]
  rw [show line (x+v) (u-v) t = x + ((1-t) • v + t • u) by unfold line; module]
  apply le_trans _ (sublower hd _ _)
  linarith only [hx,hc]

theorem gravity_lip (hd : d ≤ 3) (hk : κ ∈ Icc (0:ℝ) 40) (hr : 0 < r)
    (hx : r + 7/4 * δ ≤ len x) (hu : ‖u‖ ≤ δ) (hv : ‖v‖ ≤ δ) :
    ‖gravity κ (x+u) - gravity κ (x+v)‖ ≤ 140 / r^3 * ‖u-v‖ := by
  have hs : ∀ s ∈ Icc (0:ℝ) 1, r ≤ len (line (x+v) (u-v) s) :=
    fun _ h ↦ segment_lower hd hx hu hv h
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s a ↦ (gravity_deriv κ (x+v) (u-v) s (hr.trans_le (hs s a))).hasDerivWithinAt)
    (fun _ a ↦ norm_jac hd hk hr (hs _ (Ico_subset_Icc_self a)) (u-v))
    1 ⟨zero_le_one,le_rfl⟩
  rw [show line (x+v) (u-v) 1 = x+u by unfold line; module] at h
  simpa only [line,zero_smul,add_zero,sub_zero,mul_one] using h

theorem gravity_expansion (hd : d ≤ 3) (hk : κ ∈ Icc (0:ℝ) 40) (hr : 0 < r)
    (hx : r + 7/4 * δ ≤ len x) (hu : ‖u‖ ≤ δ) :
    ‖gravity κ (x+u) - gravity κ x - jac κ x u‖ ≤ 120 * d / r^4 * ‖u‖^2 := by
  have hs (s : ℝ) (a : s ∈ Icc (0:ℝ) 1) : r ≤ len (line x u s) := by
    have hz : ‖(0 : Vec d)‖ ≤ δ := by rw [norm_zero]; exact (norm_nonneg _).trans hu
    simpa only [add_zero,sub_zero] using segment_lower hd hx hu hz a
  let c := 240 * d / r^4 * ‖u‖^2
  have hb (s : ℝ) (a : s ∈ Ico (0:ℝ) 1) :
      ‖jac κ (line x u s) u - jac κ x u‖ ≤ c * s := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz ↦ (jac_deriv κ x u z (hr.trans_le (hs z hz))).hasDerivWithinAt)
      (fun z hz ↦ norm_hess hk hr (hs z (Ico_subset_Icc_self hz)) u)
      s (Ico_subset_Icc_self a)
    simpa only [line,zero_smul,add_zero,sub_zero] using h
  let f (s : ℝ) := gravity κ (line x u s) - gravity κ x - s • jac κ x u
  have df (s : ℝ) (a : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (jac κ (line x u s) u - jac κ x u) s := by
    simpa only [one_smul] using!
      ((gravity_deriv κ x u s (hr.trans_le (hs s a))).sub_const (gravity κ x)).sub
        ((hasDerivAt_id' s).smul_const (jac κ x u))
  have dc (s : ℝ) : HasDerivAt (fun z ↦ c/2*z^2) (c*s) s := by
    convert ((hasDerivAt_id' s).pow 2).const_mul (c/2) using 1
    ring
  have h0 : ‖f 0‖ ≤ c/2*0^2 := by simp [f,line]
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := f) (f' := fun t ↦ jac κ (line x u t) u - jac κ x u)
    (fun t ht ↦ (df t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (df t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h0 dc hb (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  simpa only [f,line,one_smul,one_pow,mul_one] using h.trans_eq
    (show c/2*1^2 = 120*d/r^4*‖u‖^2 by unfold c; ring)

end SJSUAnalysis.Edge
end
