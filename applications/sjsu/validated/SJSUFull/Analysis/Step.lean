/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Second-order autonomous equations in a Banach space. The premises record
bounds on the force, the nominal path and its transported linear variations.
They are local data and contain no premise about an exact solution.
-/

public section
noncomputable section
namespace SJSUAnalysis

open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- State is a pair of position and velocity. -/
@[expose] def field (A : E → E) (_ : ℝ) (x : E × E) : E × E := (x.2, A x.1)

/-- Input polynomials, with their accelerations, and a linearization of the force. -/
structure Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  center : ℝ → E × E
  accel : ℝ → E
  linear : ℝ → E →L[ℝ] E
  frame : ℝ → (E × E) →L[ℝ] (E × E)
  frameAccel : ℝ → E × E → E

/-- Conditions on a single step. Constants bound respectively the state
defect, frame defect, nonlinear Taylor remainder and initial frame. -/
structure Valid (j : Jet E) (A : E → E) (ε D Q B : ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  ε_small : ε ≤ 1/1000
  D_nonneg : 0 ≤ D
  Q_nonneg : 0 ≤ Q
  B_nonneg : 0 ≤ B
  centerDeriv : ∀ t ∈ window,
    HasDerivWithinAt j.center ((j.center t).2, j.accel t) window t
  accelCont : ContinuousOn j.accel window
  forceCont : ∀ u, ‖u‖ ≤ 1/100 → ContinuousOn (fun t ↦ A ((j.center t).1 + u)) window
  forceLip : ∀ t ∈ window, ∀ u, ‖u‖ ≤ 1/100 → ∀ v, ‖v‖ ≤ 1/100 →
    ‖A ((j.center t).1 + u) - A ((j.center t).1 + v)‖ ≤ 2 * ‖u - v‖
  residual : ∀ t ∈ window, ‖A (j.center t).1 - j.accel t‖ ≤ ε
  operator : ∀ t ∈ window, ∀ u, ‖j.linear t u‖ ≤ 2 * ‖u‖
  expansion : ∀ t ∈ window, ∀ u, ‖u‖ ≤ 1/100 →
    ‖A ((j.center t).1 + u) - A (j.center t).1 - j.linear t u‖ ≤ Q * ‖u‖^2
  frameDeriv : ∀ t ∈ window, ∀ w,
    HasDerivWithinAt (fun s ↦ j.frame s w) ((j.frame t w).2, j.frameAccel t w) window t
  variation : ∀ t ∈ window, ∀ w,
    ‖j.linear t (j.frame t w).1 - j.frameAccel t w‖ ≤ D * ‖w‖
  frameInitial : ∀ w, ‖j.frame 0 w‖ ≤ B * ‖w‖

/-- Displacement field relative to the nominal trajectory. -/
@[expose] def errorField (j : Jet E) (A : E → E) (t : ℝ) (z : E × E) : E × E :=
  (z.2, A ((j.center t).1 + z.1) - j.accel t)

variable {j : Jet E} {A : E → E} {ε D Q B : ℝ}
variable {x₀ : E × E} {x y : ℝ → E × E}

omit [NormedSpace ℝ E] in
theorem fstNorm (z : E × E) : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
omit [NormedSpace ℝ E] in
theorem sndNorm (z : E × E) : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _

namespace Valid
variable (h : Valid j A ε D Q B)
include h

theorem errorLip (t : ℝ) (ht : t ∈ window) :
    LipschitzOnWith 2 (errorField j A t) (closedBall 0 (1/100)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z hz y hy
  rw [mem_closedBall, dist_zero_right] at hz hy
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  change max ‖z.2 - y.2‖
    ‖(A ((j.center t).1 + z.1) - j.accel t) - (A ((j.center t).1 + y.1) - j.accel t)‖ ≤ _
  rw [sub_sub_sub_cancel_right]
  norm_num
  refine ⟨le_trans (sndNorm (z-y)) ?_, le_trans
    (h.forceLip t ht _ ((fstNorm _).trans hz) _ ((fstNorm _).trans hy)) ?_⟩
  · linarith only [norm_nonneg (z-y)]
  · exact mul_le_mul_of_nonneg_left (fstNorm (z-y)) (by norm_num)

theorem accelSize (t : ℝ) (ht : t ∈ window) (u : E) (hu : ‖u‖ ≤ 1/100) :
    ‖A ((j.center t).1 + u) - j.accel t‖ ≤ 2 * ‖u‖ + ε := by
  have ha := h.forceLip t ht u hu 0 (by norm_num)
  rw [add_zero, sub_zero] at ha
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A (j.center t).1) _).trans
    (add_le_add ha (h.residual t ht))

theorem errorSize (t : ℝ) (ht : t ∈ window) (z : E × E) (hz : ‖z‖ ≤ 1/100) :
    ‖errorField j A t z‖ ≤ 3/100 := by
  have h1 := (fstNorm z).trans hz
  have h2 := (sndNorm z).trans hz
  change max ‖z.2‖ ‖A ((j.center t).1 + z.1) - j.accel t‖ ≤ _
  exact max_le (by linarith only [h2]) ((h.accelSize _ ht _ h1).trans
    (by linarith only [h1, h.ε_small]))

theorem displacement (hx : Solves (field A) x₀ x) :
    Solves (errorField j A) (x₀ - j.center 0) (fun t ↦ x t - j.center t) := by
  refine ⟨congrArg (· - j.center 0) hx.1, ?_⟩
  intro t ht
  have hz := (hx.2 t ht).sub (h.centerDeriv t ht)
  simpa only [errorField, field, Prod.fst_sub, Prod.snd_sub, add_sub_cancel,
    Prod.mk_sub_mk] using! hz

theorem existsOrbit [CompleteSpace E] (h0 : ‖x₀ - j.center 0‖ ≤ 1/1000) :
    ∃ x, Solves (field A) x₀ x := by
  have cont (z : E × E) (hz : ‖z‖ ≤ 1/100) :
      ContinuousOn (fun t ↦ errorField j A t z) window :=
    continuousOn_const.prodMk ((h.forceCont _ ((fstNorm _).trans hz)).sub h.accelCont)
  obtain ⟨z, hz⟩ := existsSolution h0 h.errorLip cont h.errorSize
  refine ⟨fun t ↦ j.center t + z t, ?_, ?_⟩
  · simp only [hz.1, add_sub_cancel]
  · intro t ht
    have hu := (h.centerDeriv t ht).add (hz.2 t ht)
    simpa only [field, errorField, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add,
      add_sub_cancel] using! hu

theorem uniqueOrbit (h0 : ‖x₀ - j.center 0‖ ≤ 1/1000)
    (hx : Solves (field A) x₀ x) (hy : Solves (field A) x₀ y) :
    EqOn x y window := by
  have e := (h.displacement hx).unique (h.displacement hy) h0 h.errorLip h.errorSize
  intro t ht
  exact sub_left_inj.mp (e ht)

end Valid
end SJSUAnalysis
end
