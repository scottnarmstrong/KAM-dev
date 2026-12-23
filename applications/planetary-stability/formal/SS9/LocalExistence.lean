/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Arc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Existence and uniqueness of an orbit on one arc

In the error equation divide the speed error by three. This changes neither
the units of the reported state nor the interpretation of the variation.
-/

@[expose] public section
noncomputable section
namespace SS9
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scale the speed component, leaving the position component unchanged. -/
def scale (r : ℝ) (x : E × E) : E × E := (x.1, r • x.2)

private theorem scale_deriv {x : ℝ → E × E} {u : E × E} {t : ℝ} {S : Set ℝ}
    (r : ℝ) (h : HasDerivWithinAt x u S t) :
    HasDerivWithinAt (fun s ↦ scale r (x s)) (scale r u) S t :=
  ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h).prodMk
    (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t h).const_smul r)

private theorem scale_left (x : E × E) : scale 3 (scale (1/3) x) = x := by
  simp [scale, smul_smul]

/-- The equation in the scaled discrepancy. -/
def Arc.discrepancy (j : Arc E) (A : E → E) (t : ℝ) (z : E × E) : E × E :=
  ((3:ℝ) • z.2, (1/3:ℝ) • (A ((j.state t).1 + z.1) - j.accel t))

variable {A : E → E} {J : E → E → E} {j : Arc E} {h : ℝ} {a b : Vertex E} {p : Budget}
variable {x₀ : E × E} {x y : ℝ → E × E}

theorem Arc.Regular.discrepancy_lip (reg : j.Regular A J h) (t : ℝ) (ht : t ∈ Icc 0 h) :
    LipschitzOnWith 3 (j.discrepancy A t) (closedBall 0 (1/1000)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z hz y hy
  rw [mem_closedBall, dist_zero_right] at hz hy
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  dsimp only [Arc.discrepancy]
  rw [← smul_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_smul]
  norm_num
  have v := reg.lip t ht z.1 ((fst_le _).trans hz) y.1 ((fst_le _).trans hy)
  have ws : ‖z.2 - y.2‖ ≤ ‖z - y‖ := snd_le (z - y)
  have wf : ‖z.1 - y.1‖ ≤ ‖z - y‖ := fst_le (z - y)
  exact ⟨by linarith only [ws], by linarith only [v,wf,norm_nonneg (z-y)]⟩

namespace Arc.Checked
variable (c : j.Checked A J a b p h)
include c

theorem discrepancy_size (hp : p.Admissible) (reg : j.Regular A J h)
    (t : ℝ) (ht : t ∈ Icc 0 h) (z : E × E) (hz : ‖z‖ ≤ 1/1000) :
    ‖j.discrepancy A t z‖ ≤ 3/1000 := by
  have r := (fst_le _).trans hz
  have ac := c.accel_le reg t ht z.1 r
  rw [Prod.norm_def]
  dsimp only [Arc.discrepancy]
  rw [norm_smul, norm_smul]
  norm_num
  exact ⟨by linarith only [(snd_le _).trans hz], by linarith only [ac, r, hp.defect]⟩

theorem discrepancy_initial (hp : p.Admissible) (hx : ‖a.coeff x₀‖ ≤ p.R) :
    ‖scale (1/3) (x₀ - j.state 0)‖ ≤ 1/10000 := by
  rw [Prod.norm_def]
  dsimp only [scale, Prod.fst_sub, Prod.snd_sub]
  rw [norm_smul]
  norm_num
  exact ⟨by linarith only [c.initial_position hp hx, hp.start, Budget.state_nonneg],
    by linarith only [c.initial_speed hp hx, hp.start]⟩

theorem to_discrepancy (hx : Solves (field A) x₀ h x) :
    Solves (j.discrepancy A) (scale (1/3) (x₀ - j.state 0)) h
      (fun t ↦ scale (1/3) (x t - j.state t)) := by
  refine ⟨by simp only [hx.1], ?_⟩
  intro t ht
  have hz := scale_deriv (1/3) ((hx.2 t ht).sub (c.state_deriv t ht))
  simpa [scale, field, Arc.discrepancy, smul_smul, add_sub_cancel] using hz

theorem from_discrepancy
    (hy : Solves (j.discrepancy A) (scale (1/3) (x₀ - j.state 0)) h y) :
    Solves (field A) x₀ h (fun t ↦ j.state t + scale 3 (y t)) := by
  refine ⟨by simp only [hy.1, scale_left, add_sub_cancel], ?_⟩
  intro t ht
  have hz := (c.state_deriv t ht).add (scale_deriv 3 (hy.2 t ht))
  simpa [scale, field, Arc.discrepancy, smul_smul, add_sub_cancel] using! hz

theorem exists_orbit [CompleteSpace E] (hp : p.Admissible) (reg : j.Regular A J h)
    (hx : ‖a.coeff x₀‖ ≤ p.R) : ∃ x, Solves (field A) x₀ h x := by
  have hc : ∀ z, ‖z‖ ≤ 1/1000 → ContinuousOn (fun t ↦ j.discrepancy A t z) (Icc 0 h) := by
    intro z hz
    exact continuousOn_const.prodMk
      (((reg.continuous _ ((fst_le _).trans hz)).sub c.continuous).const_smul (1/3:ℝ))
  obtain ⟨y, hy⟩ := exists_solution c.duration (c.discrepancy_initial hp hx)
    reg.discrepancy_lip hc (c.discrepancy_size hp reg)
  exact ⟨_, c.from_discrepancy hy⟩

theorem unique_orbit (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x) (hy : Solves (field A) x₀ h y) :
    EqOn x y (Icc 0 h) := by
  intro t ht
  have e := (c.to_discrepancy hx).unique (c.to_discrepancy hy) c.duration.2
    (c.discrepancy_initial hp h₀) reg.discrepancy_lip (c.discrepancy_size hp reg) ht
  have d := congrArg (scale 3) e
  simpa only [scale_left, sub_left_inj] using d

theorem position_error_le (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x)
    {t : ℝ} (ht : t ∈ Icc 0 h) : ‖(x t).1 - (j.state t).1‖ ≤ 1/1000 :=
  (fst_le _).trans ((c.to_discrepancy hx).enclosed c.duration.2 (c.discrepancy_initial hp h₀)
    (c.discrepancy_size hp reg) ht)

end Arc.Checked
end SS9
end
end
