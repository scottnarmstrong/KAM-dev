/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Margins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control of both elements on any subinterval inside the preliminary regions. -/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge
variable {d : ℕ} {a b κ s t : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d} {m : Fin 3 → Margins}

@[expose] def Bounded (κ : ℝ) (c : Fin 3 → ℝ) (box : Fin 3 → Band) (y : State d) :=
  ∀ i, Within (box i) (gm κ c i) (y.1 i) (y.2 i)

@[expose] def Safe (κ : ℝ) (c : Fin 3 → ℝ) (m : Fin 3 → Margins) (y : State d) :=
  ∀ i, Guarded (m i).outer (gm κ c i) (y.1 i) (y.2 i)

@[expose] def Interior (κ : ℝ) (c : Fin 3 → ℝ) (m : Fin 3 → Margins) (y : State d) :=
  ∀ i, Strict (m i).outer (gm κ c i) (y.1 i) (y.2 i)

namespace Motion
variable (h : Motion κ c x a b) (hm : Sufficient c m)
variable (hsafe : ∀ t ∈ Icc a b, Safe κ c m (x t))
include h hm hsafe

theorem speed_bound (ht : t ∈ Icc a b) (i : Fin 3) : len (velocity x i t) ≤ (m i).speed :=
  (hsafe t ht i).speed (hm.bands i).region (h.physics.planet i) (h.positive _ ht i)
    (hm.bands i).speed (hm.bands i).speedTest

theorem perturb_bound (ht : t ∈ Icc a b) (i : Fin 3) :
    len (variationForce κ c x i t) ≤ (m i).perturbation :=
  (perturbation_bound h.physics hm.annuli (h.positive _ ht) (hsafe _ ht) i).trans (hm.force i)

theorem alpha_change (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (i : Fin 3) :
    |inverseAxis κ c x i t - inverseAxis κ c x i s| ≤ (m i).alphaSlope * |t-s| := by
  have v := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hz ↦ h.dAlpha hz i) (fun _ hz ↦ alpha_rate_bound (h.physics.planet i).1
      (h.speed_bound hm hsafe hz i) (h.perturb_bound hm hsafe hz i)) hs ht
  simpa only [Real.norm_eq_abs,Margins.alphaSlope] using v

theorem axis_change (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (i : Fin 3) :
    |axis (gm κ c i) (position x i t) (velocity x i t) -
    axis (gm κ c i) (position x i s) (velocity x i s)| ≤
      (m i).axisSlope * |t-s| := by
  have hb := (hm.bands i).region
  have h₁ := hsafe _ ht i
  have h₂ := hsafe _ hs i
  apply (inverse_lip (h₁.pos hb) (h₂.pos hb) (h₁.axes hb).2 (h₂.axes hb).2).trans
  rw [Margins.axisSlope,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.alpha_change hm hsafe hs ht i) (sq_nonneg _)

theorem ecc_change (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (i : Fin 3) :
    |ecc (gm κ c i) (position x i t) (velocity x i t) -
    ecc (gm κ c i) (position x i s) (velocity x i s)| ≤
      (m i).eccSlope * |t-s| := by
  refine length_variation (y := vector κ c x i) (a := a) (b := b) (t := t) (s := s)
    (y' := fun z ↦ eccRate (gm κ c i) (position x i z) (velocity x i z) (variationForce κ c x i z))
    (fun _ hz ↦ h.dVector hz i) (hm.bands i).eccSlope ?_ hs ht
  intro u hu
  have hr := (hsafe u hu i).radii (hm.bands i).region (h.physics.pos _) (h.positive _ hu i)
  exact ecc_rate_bound (h.physics.planet i).1 hr.2 (h.speed_bound hm hsafe hu i)
    (h.perturb_bound hm hsafe hu i)

theorem interior (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (h₀ : Bounded κ c (nodes m) (x s)) (dist : |t-s| ≤ 1/4) : Interior κ c m (x t) := by
  intro i
  have z := hm.bands i
  exact z.strict (h₀ i) ((hsafe t ht i).pos z.region)
    ((h.axis_change hm hsafe hs ht i).trans (mul_le_mul_of_nonneg_left dist z.axisSlope))
    ((h.ecc_change hm hsafe hs ht i).trans (mul_le_mul_of_nonneg_left dist z.eccSlope))

theorem target (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (h₀ : Bounded κ c (nodes m) (x s)) (dist : |t-s| ≤ 1/8) : Bounded κ c (results m) (x t) := by
  intro i
  have z := hm.bands i
  exact z.target (h₀ i) ((hsafe t ht i).pos z.region)
    ((h.axis_change hm hsafe hs ht i).trans (mul_le_mul_of_nonneg_left dist z.axisSlope))
    ((h.ecc_change hm hsafe hs ht i).trans (mul_le_mul_of_nonneg_left dist z.eccSlope))

end Motion
end SJSUAnalysis.Orbital
end
