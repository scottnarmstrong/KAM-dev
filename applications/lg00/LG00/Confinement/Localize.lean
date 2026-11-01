/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Application.GraphCert

/-!
# LG00-CONF: locating the certified torus over a given angle

No certificate data. `Kinf` is an exact torus (holomorphic on `T_ρ`, real on reals) and `K` a
reference torus (the certificate's emitted embedding, holomorphic on `T_ρ`) with
`‖Kinf − K‖ ≤ d` on `T_ρ`. With `k = Re ∘ Kinf ∘ ι` (`KAM.realRestriction`):

* `abs_act₁_sub_le`: if the `a₁`-row of `DK` is bounded by `Λ` at real points
  (`‖(DK(ι x)(ι v))_{a₁}‖ ≤ Λ ‖v‖`), then `x ↦ (k x).2 0` is `(Λ + d/ρ)`-Lipschitz (the derivative
  difference at real points is the adapter's Cauchy bound
  `KAM.Application.norm_fderiv_sub_le_of_real`).
* `norm_angle_sub_le`: `‖(k x).1 − x‖ ≤ Ū + d` if `‖K_θ(ι x) − ι x‖ ≤ Ū` at real points.
* `abs_act₁_sub_ref_le`: `|(k x).2 0 − Re K_{a₁}(ι x)| ≤ d`.
* `abs_act₁_sub_ref_of_angle` (**localization**): if `(k θ).1 = φ`, then
  `|(k θ).2 0 − Re K_{a₁}(ι φ)| ≤ (Λ + d/ρ)(Ū + d) + d`: the torus's first action over the angle
  `φ` is known from the reference torus at `φ`.
-/

public section

open Set KAM KAM.Application

namespace LG00.Confinement

variable {Kinf K : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)} {ρ d : ℝ}

/-- The real restriction is within `d` of the reference's at real points. -/
theorem norm_realRestriction_sub_le_of_strip (hρ : 0 < ρ)
    (hd : ∀ θ ∈ complexStrip 2 ρ, ‖Kinf θ - K θ‖ ≤ d) (x : Fin 2 → ℝ) :
    ‖realRestriction Kinf x - realRestriction K x‖ ≤ d := by
  rw [realRestriction, realRestriction, ← map_sub]
  exact (norm_realPartCLM₂_le _).trans (hd _ (realInclusion_mem_complexStrip hρ x))

/-- **The first action of the exact torus is Lipschitz**, from the reference's `a₁`-row bound. -/
theorem abs_act₁_sub_le (hρ : 0 < ρ) (hKinf : DifferentiableOn ℂ Kinf (complexStrip 2 ρ))
    (hr : IsRealOnReals Kinf) (hK : DifferentiableOn ℂ K (complexStrip 2 ρ))
    (hd : ∀ θ ∈ complexStrip 2 ρ, ‖Kinf θ - K θ‖ ≤ d) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x v : Fin 2 → ℝ,
      ‖(fderiv ℂ K (realInclusion 2 x) (realInclusion 2 v)).2 0‖ ≤ Λ * ‖v‖)
    (x y : Fin 2 → ℝ) :
    |(realRestriction Kinf y).2 0 - (realRestriction Kinf x).2 0| ≤ (Λ + d / ρ) * ‖y - x‖ := by
  have hR := realRestriction_fderiv hρ hKinf hr
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd _ (realInclusion_mem_complexStrip hρ 0))
  set L₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have hadiff : ∀ z, HasFDerivAt (fun x => (realRestriction Kinf x).2 0)
      (L₀.comp (fderiv ℝ (realRestriction Kinf) z)) z := fun z =>
    L₀.hasFDerivAt.comp z (hR z).1.hasFDerivAt
  have hbound : ∀ z, ‖L₀.comp (fderiv ℝ (realRestriction Kinf) z)‖ ≤ Λ + d / ρ := by
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hΛ0 (div_nonneg hd0 hρ.le))
      fun v => ?_
    have hc := congrArg (fun p => p.2 0) ((hR z).2 v)
    simp only [realInclusion₂_apply, realInclusion_apply] at hc
    have hC := norm_fderiv_sub_le_of_real hρ hKinf hK hd z
    have hdiff : ‖((fderiv ℂ Kinf (realInclusion 2 z) - fderiv ℂ K (realInclusion 2 z))
        (realInclusion 2 v)).2 0‖ ≤ d / ρ * ‖v‖ :=
      (norm_le_pi_norm _ 0).trans ((norm_snd_le _).trans
        (((fderiv ℂ Kinf (realInclusion 2 z) - fderiv ℂ K (realInclusion 2 z)).le_opNorm _).trans
          (by rw [norm_realInclusion]; exact mul_le_mul_of_nonneg_right hC (norm_nonneg v))))
    calc ‖(L₀.comp (fderiv ℝ (realRestriction Kinf) z)) v‖
        = ‖(fderiv ℂ Kinf (realInclusion 2 z) (realInclusion 2 v)).2 0‖ := by
          rw [← hc]
          simp [L₀, Real.norm_eq_abs]
      _ = ‖((fderiv ℂ Kinf (realInclusion 2 z) - fderiv ℂ K (realInclusion 2 z))
            (realInclusion 2 v)).2 0 +
            (fderiv ℂ K (realInclusion 2 z) (realInclusion 2 v)).2 0‖ := by
          simp
      _ ≤ d / ρ * ‖v‖ + Λ * ‖v‖ := (norm_add_le _ _).trans (add_le_add hdiff (hΛ z v))
      _ = (Λ + d / ρ) * ‖v‖ := by ring
  have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hadiff z).hasFDerivWithinAt) (fun z _ => hbound z) (mem_univ x) (mem_univ y)
  simpa [Real.norm_eq_abs] using h

/-- `‖(k x).1 − x‖ ≤ Ū + d` at real points. -/
theorem norm_angle_sub_le (hρ : 0 < ρ) (hd : ∀ θ ∈ complexStrip 2 ρ, ‖Kinf θ - K θ‖ ≤ d)
    {Ubar : ℝ} (hU : ∀ x : Fin 2 → ℝ, ‖(K (realInclusion 2 x)).1 - realInclusion 2 x‖ ≤ Ubar)
    (x : Fin 2 → ℝ) : ‖(realRestriction Kinf x).1 - x‖ ≤ Ubar + d := by
  have h1 : ‖(realRestriction Kinf x).1 - (realRestriction K x).1‖ ≤ d :=
    (norm_fst_le _).trans (by simpa using norm_realRestriction_sub_le_of_strip hρ hd x)
  have h2 : ‖(realRestriction K x).1 - x‖ ≤ Ubar := by
    have : (realRestriction K x).1 - x =
        realPartCLM 2 ((K (realInclusion 2 x)).1 - realInclusion 2 x) := by
      ext i
      simp [realRestriction]
    rw [this]
    exact (norm_realPartCLM_le _).trans (hU x)
  calc ‖(realRestriction Kinf x).1 - x‖
      = ‖((realRestriction Kinf x).1 - (realRestriction K x).1) +
          ((realRestriction K x).1 - x)‖ := by congr 1; abel
    _ ≤ d + Ubar := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = Ubar + d := add_comm _ _

/-- `|(k x).2 0 − Re K_{a₁}(ι x)| ≤ d` at real points. -/
theorem abs_act₁_sub_ref_le (hρ : 0 < ρ) (hd : ∀ θ ∈ complexStrip 2 ρ, ‖Kinf θ - K θ‖ ≤ d)
    (x : Fin 2 → ℝ) :
    |(realRestriction Kinf x).2 0 - ((K (realInclusion 2 x)).2 0).re| ≤ d := by
  have h := norm_realRestriction_sub_le_of_strip hρ hd x
  have h' : |(realRestriction Kinf x - realRestriction K x).2 0| ≤ d := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (realRestriction Kinf x - realRestriction K x).2 0).trans
      ((norm_snd_le _).trans h)
  simpa [realRestriction] using h'

/-- **Localization**: over the angle `φ` (`(k θ).1 = φ`), the exact torus's first action is within
`(Λ + d/ρ)(Ū + d) + d` of the reference's at `φ`. -/
theorem abs_act₁_sub_ref_of_angle (hρ : 0 < ρ)
    (hKinf : DifferentiableOn ℂ Kinf (complexStrip 2 ρ)) (hr : IsRealOnReals Kinf)
    (hK : DifferentiableOn ℂ K (complexStrip 2 ρ))
    (hd : ∀ θ ∈ complexStrip 2 ρ, ‖Kinf θ - K θ‖ ≤ d) {Λ Ubar : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x v : Fin 2 → ℝ,
      ‖(fderiv ℂ K (realInclusion 2 x) (realInclusion 2 v)).2 0‖ ≤ Λ * ‖v‖)
    (hU : ∀ x : Fin 2 → ℝ, ‖(K (realInclusion 2 x)).1 - realInclusion 2 x‖ ≤ Ubar)
    {φ θ : Fin 2 → ℝ} (hθ : (realRestriction Kinf θ).1 = φ) :
    |(realRestriction Kinf θ).2 0 - ((K (realInclusion 2 φ)).2 0).re| ≤
      (Λ + d / ρ) * (Ubar + d) + d := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd _ (realInclusion_mem_complexStrip hρ 0))
  have hdist : ‖θ - φ‖ ≤ Ubar + d := by
    have h := norm_angle_sub_le hρ hd hU θ
    rwa [hθ, norm_sub_rev] at h
  have h1 := abs_act₁_sub_le hρ hKinf hr hK hd hΛ0 hΛ φ θ
  have h2 := abs_act₁_sub_ref_le hρ hd φ
  have hc : 0 ≤ Λ + d / ρ := add_nonneg hΛ0 (div_nonneg hd0 hρ.le)
  calc |(realRestriction Kinf θ).2 0 - ((K (realInclusion 2 φ)).2 0).re|
      ≤ |(realRestriction Kinf θ).2 0 - (realRestriction Kinf φ).2 0| +
          |(realRestriction Kinf φ).2 0 - ((K (realInclusion 2 φ)).2 0).re| := abs_sub_le _ _ _
    _ ≤ (Λ + d / ρ) * ‖θ - φ‖ + d := add_le_add h1 h2
    _ ≤ (Λ + d / ρ) * (Ubar + d) + d := by gcongr

end LG00.Confinement
