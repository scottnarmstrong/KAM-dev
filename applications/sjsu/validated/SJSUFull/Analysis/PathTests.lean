/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.LocalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local uniform polynomial tests imply both real residual inequalities. -/
public section
noncomputable section
namespace SJSUAnalysis
open Set Edge Radial
variable {d : ℕ} {a : Tolerances} {κ ε D : ℝ} {c m : Fin 3 → ℝ}
variable {p : EdgeFamily d} {j : PathData d}

theorem Admissible.nonneg (ha : Admissible a ε D) : 0 ≤ a.variation :=
  add_nonneg (div_nonneg ha.jacobian (by norm_num)) (mul_nonneg (by norm_num) ha.radial)

theorem EdgeTest.direction {x : ℝ → Vec d} {b : EdgeData d} {L : ℝ}
    (h : EdgeTest κ a L x b) (ha : Admissible a ε D) (dim : d ≤ 3)
    (hk : κ ∈ Icc (39:ℝ) 40) (hl : 5 ≤ L) {t : ℝ} (ht : t ∈ window) (u : Vec d) :
    ‖jac κ (x t) u - b.jacobian t u‖ ≤ a.variation * ‖u‖ :=
  jacobian_bound dim (by linarith only [h.radial.lower ht,hl,ha.square])
    (h.radial.error hk hl ha.square ht) ha.jacobian (h.jacobian t ht u)

theorem EdgeTests.variation (h : EdgeTests κ a p j) (ha : Admissible a ε D)
    (hm : MassTest κ c m a) (dim : d ≤ 3) {t : ℝ} (ht : t ∈ window)
    (u : Configuration d) :
    ‖newtonJac κ c (nominal j t) u - approximateTangent p m t u‖ ≤
      (126*a.mass+2*a.variation)*‖u‖ := by
  have hd := h.distance ha ht
  rw [newtonJac,approximateTangent]
  refine le_trans (assemblyError (a := 18*‖u‖) (b := 18*(2*‖u‖)) (e := a.variation*‖u‖)
    (r := a.variation*(2*‖u‖)) hm.close hm.approx ?_ ?_ ?_ ?_) ?_
  · intro i
    exact (tangent_bound dim hm.gm (le_trans (by norm_num) (hd.solar i)) (u i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by norm_num))
  · intro i k ne
    exact (tangent_bound dim hm.gm (le_trans (by norm_num) (hd.pair i k ne)) _).trans
      (mul_le_mul_of_nonneg_left (pair_norm _ i k) (by norm_num))
  · intro i
    exact ((h.solar i).direction ha dim hm.gm (by norm_num) ht (u i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) ha.nonneg)
  · intro i k ne
    exact ((h.pair i k ne).direction ha dim hm.gm le_rfl ht _).trans
      (mul_le_mul_of_nonneg_left (pair_norm _ i k) ha.nonneg)
  · linarith only [mul_nonneg ha.nonneg (norm_nonneg u)]

/-- No inverse powers of distances occur in these tests. -/
structure PathTests (κ : ℝ) (m : Fin 3 → ℝ) (a : Tolerances)
    (p : EdgeFamily d) (j : PathData d) : Prop where
  centerDeriv : ∀ t ∈ window, HasDerivWithinAt j.center ((j.center t).2, j.accel t) window t
  accelCont : ContinuousOn j.accel window
  frameDeriv : ∀ t ∈ window, ∀ w,
    HasDerivWithinAt (fun s ↦ j.frame s w) ((j.frame t w).2, j.frameAccel t w) window t
  edges : EdgeTests κ a p j
  state : ∀ t ∈ window, ‖approximateForce p m j t - j.accel t‖ ≤ a.center
  position : ∀ t ∈ window, ∀ w, ‖(j.frame t w).1‖ ≤ a.position * ‖w‖
  variation : ∀ t ∈ window, ∀ w,
    ‖approximateTangent p m t (j.frame t w).1 - j.frameAccel t w‖ ≤ a.frame * ‖w‖

theorem PathTests.residuals (h : PathTests κ m a p j) (ha : Admissible a ε D)
    (hm : MassTest κ c m a) (dim : d ≤ 3) : Residuals κ c j ε D := by
  refine ⟨h.centerDeriv, h.accelCont, h.frameDeriv,
    fun _ ht ↦ h.edges.distance ha ht, ?_, ?_⟩
  · intro t ht
    apply (norm_sub_le_norm_sub_add_norm_sub _ (approximateForce p m j t) _).trans
    exact (add_le_add (h.edges.force ha hm ht) (h.state _ ht)).trans ha.state
  · intro t ht w
    have hn := add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 126) ha.mass)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.nonneg)
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (approximateTangent p m t (j.frame t w).1) _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right ha.variation (norm_nonneg _))
    rw [Tolerances.frameError,add_mul,mul_assoc]
    exact add_le_add ((h.edges.variation ha hm dim ht _).trans
      (mul_le_mul_of_nonneg_left (h.position _ ht _) hn)) (h.variation _ ht _)

end SJSUAnalysis
end
