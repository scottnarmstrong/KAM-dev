/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Turn.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Projecting a spatial orbit and tracking its velocity on both sides of a step
-/
@[expose] public section
noncomputable section
namespace K47N.Turn
open K47 K47.Log K47.Edge K47.Packed K47.Coeff Set

structure Accurate (p q : Point4) : Prop where
  x : |p.x - q.x| ≤ 1/10^12
  y : |p.y - q.y| ≤ 1/10^12
  u : |p.u - q.u| ≤ 1/10^12
  v : |p.v - q.v| ≤ 1/10^12

theorem coordinate_error (i : Fin 4) (a : Fin 3) {p q : Configuration 3}
    (h : ‖p - q‖ ≤ 3 * (2/10^17)) :
    |project i p a - project i q a| ≤ 1/10^12 := by
  have b : ‖project i p - project i q‖ ≤ 1/10^12 := by
    rw [project,project,sub_sub_sub_comm,← smul_sub]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_bounds i).1]
    have hi : ‖p i - q i‖ ≤ 3 * (2/10^17) := (norm_le_pi_norm (p-q) i).trans h
    have hz : ‖p 0 - q 0‖ ≤ 3 * (2/10^17) := (norm_le_pi_norm (p-q) 0).trans h
    have w := mul_le_mul (weight_bounds i).2.le hz (norm_nonneg _) (by norm_num)
    linarith only [hi,w]
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using
    (norm_le_pi_norm (project i p - project i q) a).trans b

theorem accurate (i : Fin 4) {p : State 3} {v : Node}
    (h : ‖p - readPoint v.point‖ ≤ 3 * (2/10^17)) :
    Accurate (xy i p) (sample v i) := by
  rw [← at_point]
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at h
  exact ⟨coordinate_error i 0 h.1,coordinate_error i 1 h.1,
         coordinate_error i 0 h.2,coordinate_error i 1 h.2⟩

structure Smooth (i : Fin 4) (x : ℝ → Point4) (T : ℝ) : Prop where
  dx : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (x s).x) (x t).u (Icc 0 T) t
  dy : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (x s).y) (x t).v (Icc 0 T) t
  du : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, |(x t).u - (x s).u| ≤ cap i * |t-s|
  dv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, |(x t).v - (x s).v| ≤ cap i * |t-s|

theorem projected_deriv (i : Fin 4) (a : Fin 3) {q : ℝ → Configuration 3}
    {v : Configuration 3} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt q v s t) :
    HasDerivWithinAt (fun r ↦ project i (q r) a) (project i v a) s t := by
  have part (j : Fin 4) : HasDerivWithinAt (fun r ↦ q r j a) (v j a) s t := by
    let pick : Configuration 3 →L[ℝ] Vec 3 := ContinuousLinearMap.proj j
    let ax : Vec 3 →L[ℝ] ℝ := ContinuousLinearMap.proj a
    exact (ax.comp pick).hasFDerivAt.comp_hasDerivWithinAt t h
  exact (part i).sub ((part 0).const_mul (weight i))

theorem change_bound {f g : ℝ → ℝ} {s : Set ℝ} {a : ℝ} (hs : Convex ℝ s)
    (df : ∀ t ∈ s, HasDerivWithinAt f (g t) s t) (b : ∀ t ∈ s, |g t| ≤ a)
    (t : ℝ) (ht : t ∈ s) (u : ℝ) (hu : u ∈ s) : |f t - f u| ≤ a * |t-u| := by
  simpa only [Real.norm_eq_abs] using hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    df (fun r h ↦ by rw [Real.norm_eq_abs]; exact b r h) hu ht

theorem physical_smooth {x : ℝ → State 3} {T : ℝ}
    (ode : Follows (newton Data.kappa Data.masses) x 0 T)
    (loc : ∀ t ∈ Icc 0 T, InBands (x t).1) (i : Fin 4) :
    Smooth i (fun t ↦ xy i (x t)) T := by
  let A : Configuration 3 → Configuration 3 := newton Data.kappa Data.masses
  have speed (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s ↦ (x s).1) (x t).2 (Icc 0 T) t :=
    (ContinuousLinearMap.fst ℝ (Configuration 3)
      (Configuration 3)).hasFDerivAt.comp_hasDerivWithinAt t
      (ode t ht)
  have accel (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s ↦ (x s).2) (A (x t).1) (Icc 0 T) t :=
    (ContinuousLinearMap.snd ℝ (Configuration 3)
      (Configuration 3)).hasFDerivAt.comp_hasDerivWithinAt t
      (ode t ht)
  have bound (a : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 T) :
      |project i (A (x t).1) a| ≤ cap i := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ a).trans (acceleration_bound (loc _ ht) i)
  exact ⟨fun t ht ↦ projected_deriv i 0 (speed t ht),fun t ht ↦ projected_deriv i 1 (speed t ht),
    change_bound (convex_Icc 0 T) (fun t ht ↦ projected_deriv i 0 (accel t ht)) (bound 0),
    change_bound (convex_Icc 0 T) (fun t ht ↦ projected_deriv i 1 (accel t ht)) (bound 1)⟩

end K47N.Turn
end
end
