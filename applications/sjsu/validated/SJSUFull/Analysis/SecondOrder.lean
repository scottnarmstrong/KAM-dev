/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Sharp estimates for a second order equation on a quarter-year interval.
Time is measured in the direction of integration. For negative time the
velocity used in this lemma is the negative of the physical velocity.
-/

public section
noncomputable section
namespace SJSUAnalysis

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z v a : ℝ → E} {r b : ℝ}

/-- The local interval for a step. -/
@[expose] def window : Set ℝ := Icc 0 (1/4)

theorem atStart : 0 ∈ window := ⟨le_rfl, by norm_num⟩
theorem atEnd : (1/4 : ℝ) ∈ window := ⟨by norm_num, le_rfl⟩

private theorem speedBound (hv : ∀ t ∈ window, HasDerivWithinAt v (a t) window t)
    (hv0 : ‖v 0‖ ≤ r) (ha : ∀ t ∈ window, ‖a t‖ ≤ b) {t : ℝ} (ht : t ∈ window) :
    ‖v t‖ ≤ r + b*t := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hv
    (fun s hs ↦ ha s (Ico_subset_Icc_self hs)) t ht
  rw [sub_zero] at h
  calc
    ‖v t‖ ≤ ‖v t - v 0‖ + ‖v 0‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith only [h, hv0]

private theorem positionBound
    (hz : ∀ t ∈ window, HasDerivWithinAt z (v t) window t)
    (hv : ∀ t ∈ window, HasDerivWithinAt v (a t) window t)
    (hz0 : ‖z 0‖ ≤ r) (hv0 : ‖v 0‖ ≤ r)
    (ha : ∀ t ∈ window, ‖a t‖ ≤ b) {t : ℝ} (ht : t ∈ window) :
    ‖z t‖ ≤ r + r*t + b/2*t^2 := by
  let B (s : ℝ) := r + r*s + b/2*s^2
  have hB (s : ℝ) : HasDerivAt B (r + b*s) s := by
    have d := ((hasDerivAt_const s r).add ((hasDerivAt_id' s).const_mul r)).add
      (((hasDerivAt_id' s).pow 2).const_mul (b/2))
    convert d using 1
    ring
  have hh : ‖z 0‖ ≤ B 0 := by simpa [B] using hz0
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := z) (f' := v) (B := B) (B' := fun s ↦ r + b*s)
    (fun x hx ↦ (hz _ hx).continuousWithinAt)
    (fun x hx ↦ (hz _ (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    hh hB (fun _ hx ↦ speedBound hv hv0 ha (Ico_subset_Icc_self hx)) ht

/-- Two integrations with a linear term in the acceleration.
The constant 1/30 includes the factor 1/2 from the second integral. -/
theorem secondOrderBound
    (hz : ∀ t ∈ window, HasDerivWithinAt z (v t) window t)
    (hv : ∀ t ∈ window, HasDerivWithinAt v (a t) window t)
    (hz0 : ‖z 0‖ ≤ r) (hv0 : ‖v 0‖ ≤ r) (hb : 0 ≤ b)
    (ha : ∀ t ∈ window, ‖a t‖ ≤ 2*‖z t‖ + b) :
    ∀ t ∈ window, ‖z t‖ ≤ 4*r/3 + b/30 ∧ ‖v t‖ ≤ 5*r/3 + 4*b/15 := by
  have hr := (norm_nonneg _).trans hz0
  have hc : ContinuousOn z window := fun t ht ↦ (hz _ ht).continuousWithinAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, atStart⟩ hc.norm
  let M := 2*‖z s‖ + b
  have hm : 0 ≤ M := add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hb
  have ham (x : ℝ) (hx : x ∈ window) : ‖a x‖ ≤ M :=
    (ha _ hx).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (show ‖z x‖ ≤ ‖z s‖ from hmax hx) (by norm_num : (0:ℝ) ≤ 2)) b)
  have ps := positionBound hz hv hz0 hv0 ham hs
  have hsq := pow_le_pow_left₀ hs.1 hs.2 2
  have hq : ‖z s‖ ≤ 4*r/3 + b/30 := by
    have p := mul_le_mul_of_nonneg_left hs.2 hr
    have q := mul_le_mul_of_nonneg_left hsq (div_nonneg hm (by norm_num : (0:ℝ) ≤ 2))
    dsimp only [M] at ps q
    linarith only [ps, p, q]
  intro t ht
  refine ⟨le_trans (show ‖z t‖ ≤ ‖z s‖ from hmax ht) hq, ?_⟩
  have sp := speedBound hv hv0 ham ht
  have pq := mul_le_mul_of_nonneg_left ht.2 hm
  dsimp only [M] at sp pq
  linarith only [sp, pq, hq]

end SJSUAnalysis
end
