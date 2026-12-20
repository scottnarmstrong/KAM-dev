/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.ElementRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Euclidean bounds and the mean value estimate using a scalar projection. -/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Edge Set
variable {d : ℕ} {a b s t γ V U R H : ℝ} {q v p : Vec d}

theorem alpha_rate_bound (hg : 39 ≤ γ) (hv : len v ≤ V) (hp : len p ≤ U) :
    ‖alphaRate γ v p‖ ≤ 2*V*U/39 := by
  have hv0 := (len_nonneg _).trans hv
  have hu0 := (len_nonneg _).trans hp
  have hg0 : 0 < γ := by linarith only [hg]
  rw [alphaRate,Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_of_pos hg0,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := (dot_bound v p).trans (mul_le_mul hv hp (len_nonneg _) hv0)
  exact (div_le_div_of_nonneg_right (show 2*|dot v p| ≤ 2*V*U by linarith only [he])
    hg0.le).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hg)

theorem ecc_rate_bound (hg : 39 ≤ γ) (hq : len q ≤ R) (hv : len v ≤ V) (hp : len p ≤ U) :
    len (eccRate γ q v p) ≤ 2*R*V*U/39 := by
  have hr0 := (len_nonneg _).trans hq
  have hv0 := (len_nonneg _).trans hv
  have hu0 := (len_nonneg _).trans hp
  have hg0 : 0 < γ := by linarith only [hg]
  rw [eccRate,len_smul,abs_of_nonneg (by positivity : 0 ≤ 1/γ)]
  have hc : len q * len v * len p ≤ R*V*U :=
    mul_le_mul (mul_le_mul hq hv (len_nonneg _) hr0) hp (len_nonneg _) (mul_nonneg hr0 hv0)
  apply le_trans (mul_le_mul_of_nonneg_left
    ((triangle _ _).trans (add_le_add (skew q v p) (skew q p v))) (by positivity))
  rw [mul_right_comm (len q) (len p)]
  calc
    _ ≤ 1/39 * (R*V*U + R*V*U) := mul_le_mul
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hg) (add_le_add hc hc)
      (by have := len_nonneg q; have := len_nonneg v; have := len_nonneg p; positivity)
      (by norm_num)
    _ = _ := by ring

/-- This avoids differentiating the magnitude of the eccentricity at zero. -/
theorem length_variation {y y' : ℝ → Vec d}
    (hy : ∀ u ∈ Icc a b, HasDerivWithinAt y (y' u) (Icc a b) u)
    (hH : 0 ≤ H) (h : ∀ u ∈ Icc a b, len (y' u) ≤ H)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |len (y t)-len (y s)| ≤ H*|t-s| := by
  let w := y t - y s
  apply (len_distance _ _).trans
  change len w ≤ _
  rcases (len_nonneg w).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hH (abs_nonneg _)
  have pd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun z ↦ dot (y z) w) (dot (y' u) w) (Icc a b) u := by
    have dd := dot_deriv (hy u hu) (hasDerivWithinAt_const u (Icc a b) w)
    simpa only [show dot (y u) 0 = 0 by simp [dot],add_zero] using dd
  have pb (u : ℝ) (hu : u ∈ Icc a b) : ‖dot (y' u) w‖ ≤ H*len w := by
    rw [Real.norm_eq_abs]
    exact (dot_bound _ _).trans (mul_le_mul_of_nonneg_right (h _ hu) hp.le)
  have hv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le pd pb hs ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← dot_sub,show y t-y s = w from rfl,
    dot_self,← len_sq,abs_of_nonneg (sq_nonneg _),sq,mul_right_comm H] at hv
  exact le_of_mul_le_mul_right hv hp

end SJSUAnalysis.Orbital
end
