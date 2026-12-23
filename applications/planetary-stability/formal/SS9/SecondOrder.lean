/-
Copyright (c) 2026. All rights reserved.
Adapted from the SJSU analysis of second-order equations.
-/
module
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Local estimates in scaled time

Separate the position and speed mismatches at the left endpoint. This
retains a factor of the step duration in the estimate for the right endpoint.
-/

public section
noncomputable section
namespace SS9
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z v a : ℝ → E} {r b d h : ℝ}

private theorem speed_le (hv : ∀ t ∈ Icc 0 h, HasDerivWithinAt v (a t) (Icc 0 h) t)
    (hv₀ : ‖v 0‖ ≤ d) (ha : ∀ t ∈ Icc 0 h, ‖a t‖ ≤ b) {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖v t‖ ≤ d + b * t := by
  have ht' := norm_image_sub_le_of_norm_deriv_le_segment' hv
    (fun s hs ↦ ha s (Ico_subset_Icc_self hs)) t ht
  rw [sub_zero] at ht'
  exact (norm_le_norm_sub_add (v t) (v 0)).trans (by linarith only [ht', hv₀])

private theorem position_le
    (hz : ∀ t ∈ Icc 0 h, HasDerivWithinAt z (v t) (Icc 0 h) t)
    (hv : ∀ t ∈ Icc 0 h, HasDerivWithinAt v (a t) (Icc 0 h) t)
    (hz₀ : ‖z 0‖ ≤ r) (hv₀ : ‖v 0‖ ≤ d)
    (ha : ∀ t ∈ Icc 0 h, ‖a t‖ ≤ b) {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖z t‖ ≤ r + d*t + b/2*t^2 := by
  let B (s : ℝ) := r + d*s + b/2*s^2
  have hB (s : ℝ) : HasDerivAt B (d + b*s) s := by
    have dd := ((hasDerivAt_const s r).add ((hasDerivAt_id' s).const_mul d)).add
      (((hasDerivAt_id' s).pow 2).const_mul (b/2))
    convert dd using 1
    ring
  have hh : ‖z 0‖ ≤ B 0 := by simpa [B] using hz₀
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := z) (f' := v) (B := B) (B' := fun s ↦ d + b*s)
    (fun x hx ↦ (hz _ hx).continuousWithinAt)
    (fun x hx ↦ (hz _ (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    hh hB (fun _ hx ↦ speed_le hv hv₀ ha (Ico_subset_Icc_self hx)) ht

/-- Two integrations with a Lipschitz constant of eight in the acceleration. -/
theorem second_order_le
    (hh : h ∈ Icc (1/8 : ℝ) (1/4))
    (hz : ∀ t ∈ Icc 0 h, HasDerivWithinAt z (v t) (Icc 0 h) t)
    (hv : ∀ t ∈ Icc 0 h, HasDerivWithinAt v (a t) (Icc 0 h) t)
    (hz₀ : ‖z 0‖ ≤ r) (hv₀ : ‖v 0‖ ≤ d) (hb : 0 ≤ b)
    (ha : ∀ t ∈ Icc 0 h, ‖a t‖ ≤ 8*‖z t‖ + b) :
    ∀ t ∈ Icc 0 h,
      ‖z t‖ ≤ (r + d/4 + b/32)/(3/4) ∧
      ‖v t‖ ≤ d + (8 * ((r + d/4 + b/32)/(3/4)) + b) * t := by
  have hd := (norm_nonneg _).trans hv₀
  have hc : ContinuousOn z (Icc 0 h) := fun t ht ↦ (hz _ ht).continuousWithinAt
  have start : (0:ℝ) ∈ Icc 0 h := ⟨le_rfl, le_trans (by norm_num) hh.1⟩
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, start⟩ hc.norm
  let M := 8*‖z s‖ + b
  have hm : 0 ≤ M := add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hb
  have ham (x : ℝ) (hx : x ∈ Icc 0 h) : ‖a x‖ ≤ M :=
    (ha _ hx).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (show ‖z x‖ ≤ ‖z s‖ from hmax hx) (by norm_num : (0:ℝ) ≤ 8)) b)
  have ps := position_le hz hv hz₀ hv₀ ham hs
  have hq : ‖z s‖ ≤ (r + d/4 + b/32)/(3/4) := by
    have hs' := hs.2.trans hh.2
    have u := mul_le_mul_of_nonneg_left hs' hd
    have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs' 2)
      (div_nonneg hm (by norm_num : (0:ℝ) ≤ 2))
    dsimp only [M] at ps w
    linarith only [ps, u, w]
  intro t ht
  refine ⟨le_trans (show ‖z t‖ ≤ ‖z s‖ from hmax ht) hq, ?_⟩
  exact (speed_le hv hv₀ ham ht).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 8)) b) ht.1) d)

/-- With no position mismatch, every component at the end costs at most
a constant times the step duration. -/
theorem endpoint_le {w : ℝ → E × E}
    (hh : h ∈ Icc (1/8 : ℝ) (1/4))
    (hw : ∀ t ∈ Icc 0 h, HasDerivWithinAt w ((w t).2, a t) (Icc 0 h) t)
    (hz₀ : (w 0).1 = 0) (hv₀ : ‖(w 0).2‖ ≤ d) (hb : 0 ≤ b)
    (ha : ∀ t ∈ Icc 0 h, ‖a t‖ ≤ 8*‖(w t).1‖ + b) :
    ‖w h‖ ≤ h * ((b + 8*d)/(3/4)) := by
  have hd := (norm_nonneg _).trans hv₀
  have q := second_order_le (z := fun s ↦ (w s).1) (v := fun s ↦ (w s).2)
    (a := a) (r := 0) hh
    (fun s hs ↦ (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hw s hs))
    (fun s hs ↦ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hw s hs))
    (by rw [hz₀, norm_zero]) hv₀ hb ha h ⟨le_trans (by norm_num) hh.1, le_rfl⟩
  have u := mul_le_mul_of_nonneg_right hh.1 hd
  have v := mul_le_mul_of_nonneg_right hh.1 hb
  exact max_le (by linarith only [q.1, u, v, hd, hb]) (by linarith only [q.2, u])

end SS9
end
end
