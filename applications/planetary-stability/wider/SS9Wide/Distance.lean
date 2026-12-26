/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Family
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A macroscopic displacement in a correlated family

For a single common change of the initial length scale and a
260-second shift along the physical orbit, the x position of the Earth–Moon
barycentre moves by more than 7,500 km. All the bodies move together in
this construction. The bound is on a projection, never on a ball.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Data SS9.Edge SS9.Bands SS9.ExtendedAxis SS9L SS9L.Size Set

def delay : ℝ := 260/31557600
def metres : ℝ := 149597870700

theorem acceleration_cap {q : Configuration 3} (sep : Separated q) :
    ‖acceleration q‖ ≤ 4100 := by
  have edge {p : Vec 3} (far : 1/10 ≤ len p) : ‖gravity muSun p‖ ≤ 4000 := by
    have d := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10) far
    have μ : 0 ≤ muSun := le_trans (by norm_num) solar_constants.1
    change ‖(muSun / len p ^ 3) • p‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_le_len _) (by positivity :
      0 ≤ muSun / len p ^ 3)).trans ?_
    rw [show muSun / len p ^ 3 * len p = muSun / len p ^ 2 by field_simp]
    exact (div_le_div₀ (by norm_num : (0:ℝ) ≤ 40) solar_constants.2 (by norm_num : (0:ℝ) < (1/10)^2)
      (pow_le_pow_left₀ (by norm_num) far 2)).trans (by norm_num)
  rw [acceleration,newton_def]
  exact (assemble_norm (a := 4000) (b := 4000) parameters.mass (by norm_num) (by norm_num)
    (fun i ↦ edge (by linarith only [sep.1 i]))
    (fun i k ne ↦ edge (by linarith only [sep.2 i k ne]))).trans (by norm_num)

theorem linear_position {x : ℝ → State 3} {T : ℝ} (u : Orbit x T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(x t).1 - t • (x 0).2 - (x 0).1‖ ≤ (4100*t)*t := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have dv (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun r ↦ (x r).2) (acceleration (x s).1) (Icc 0 t) s :=
    ((ContinuousLinearMap.snd ℝ (Configuration 3)
      (Configuration 3)).hasFDerivAt.comp_hasDerivWithinAt
      s (u.ode s (sub hs))).mono sub
  have bound (s : ℝ) (hs : s ∈ Ico 0 t) : ‖(x s).2 - (x 0).2‖ ≤ 4100*t := by
    have v := norm_image_sub_le_of_norm_deriv_le_segment' dv
      (fun r hr ↦ acceleration_cap (u.sep r (sub (Ico_subset_Icc_self hr)))) s
      (Ico_subset_Icc_self hs)
    rw [sub_zero] at v
    exact v.trans (mul_le_mul_of_nonneg_left hs.2.le (by norm_num))
  have dq (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun r ↦ (x r).1 - r • (x 0).2) ((x s).2 - (x 0).2) (Icc 0 t) s := by
    have w := ((ContinuousLinearMap.fst ℝ (Configuration 3)
      (Configuration 3)).hasFDerivAt.comp_hasDerivWithinAt
      s (u.ode s (sub hs))).mono sub
    have b := (hasDerivAt_id' s).smul_const (x 0).2
    rw [one_smul] at b
    exact w.sub b.hasDerivWithinAt
  have p := norm_image_sub_le_of_norm_deriv_le_segment' dq bound t ⟨ht.1,le_rfl⟩
  simpa only [zero_smul,sub_zero] using p

theorem delayed_motion {x : ℝ → State 3} (u : Orbit x 1000000)
    (ini : x 0 = initial) :
    7500000 < metres * ((dilate stretch (x delay)).1 2 0 - initial.1 2 0) := by
  have p := linear_position u (show delay ∈ Icc 0 1000000 by norm_num [delay])
  rw [ini] at p
  let e := (x delay).1 - delay • initial.2 - initial.1
  have small : ‖e‖ ≤ (4100*delay)*delay := p
  have c := (norm_le_pi_norm (e 2) 0).trans ((norm_le_pi_norm e 2).trans small)
  rw [Real.norm_eq_abs] at c
  have diff := (abs_le.mp c).1
  simp only [e,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at diff
  have v : (614:ℝ)/100 ≤ initial.2 2 0 := by
    norm_num [initial,scale,epoch,velocities]
  have q : 0 ≤ initial.1 2 0 := by norm_num [initial,scale,epoch,positions]
  simp only [dilate,Pi.smul_apply,smul_eq_mul]
  unfold delay at diff
  unfold delay stretch metres
  linarith only [q,v,diff]

variable {m n : ℕ} {u v w z : SS9.Wide.Node}

theorem displaced (h : Part 0 19200000 n u v) (g : Part 19200000 128000000 m w z)
    (matchFrames : Interface u v w) :
    ∃ x : ℝ → State 3, x 0 = initial ∧ Follows acceleration x 0 1000000 ∧
      7500000 < metres * ((dilate stretch (x delay)).1 2 0 - initial.1 2 0) ∧
      Detailed (dilate stretch (x delay)) 1000000 := by
  have near : ‖initial - initial‖ ≤ (106:ℝ)/10^30 := by norm_num
  obtain ⟨x,hx,U⟩ := Tight.ok.orbit h g matchFrames (uniform_window near)
  exact ⟨x,hx,U.ode,delayed_motion U hx,U.similar (delayed ⟨by norm_num [delay],le_rfl⟩)⟩

end SS9Wide
end
end
