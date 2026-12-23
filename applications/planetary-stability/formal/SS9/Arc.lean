/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Comparison
public import SS9.Cauchy
public import SS9.SecondOrder
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Data along one arc

An arc carries a proposed trajectory and its transported frame. The arc
derivatives below are with respect to the scaled physical time, after
rescaling the power series on the unit interval. The error in the starting
velocity is allowed explicitly in both the position series and the frame.
-/

@[expose] public section
noncomputable section
namespace SS9
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The state and an invertible linear change of coordinates at a mesh point. -/
structure Vertex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  center : E × E
  frame : (E × E) ≃ₗ[ℝ] (E × E)

/-- The data used on the interior of a step, including both one-sided limits. -/
structure Arc (E : Type*) where
  state : ℝ → E × E
  accel : ℝ → E
  basis : ℝ → E × E → E × E
  second : ℝ → E × E → E

/-- The first-order equation corresponding to the acceleration field. -/
def field (A : E → E) (_ : ℝ) (x : E × E) : E × E := (x.2, A x.1)

/-- The coefficients of the actual discrepancy in the basis at a mesh point. -/
def Vertex.coeff (v : Vertex E) (x : E × E) : E × E :=
  v.frame.symm (x - v.center)

theorem Vertex.reconstruct (v : Vertex E) (x : E × E) :
    v.frame (v.coeff x) = x - v.center := v.frame.apply_symm_apply _

/-- The two induced norm tests at a mesh point. -/
structure Vertex.Bounded (v : Vertex E) (p : Budget) : Prop where
  forward : ∀ w, ‖v.frame w‖ ≤ p.B * ‖w‖
  backward : ∀ w, ‖v.frame.symm w‖ ≤ p.C * ‖w‖

/-- The checks on the two proposed curves. The map J is the actual
gravitational derivative at the indicated position. -/
structure Arc.Checked (j : Arc E) (A : E → E) (J : E → E → E)
    (a b : Vertex E) (p : Budget) (h : ℝ) : Prop where
  duration : h ∈ Icc (1/8 : ℝ) (1/4)
  left : a.Bounded p
  right : b.Bounded p
  state_deriv : ∀ t ∈ Icc 0 h, HasDerivWithinAt j.state
    ((j.state t).2, j.accel t) (Icc 0 h) t
  continuous : ContinuousOn j.accel (Icc 0 h)
  basis_deriv : ∀ t ∈ Icc 0 h, ∀ w, HasDerivWithinAt (fun s ↦ j.basis s w)
    ((j.basis t w).2, j.second t w) (Icc 0 h) t
  residual : ∀ t ∈ Icc 0 h, ‖A (j.state t).1 - j.accel t‖ ≤ p.ε
  variation : ∀ t ∈ Icc 0 h, ∀ w,
    ‖J (j.state t).1 (j.basis t w).1 - j.second t w‖ ≤ p.D * ‖w‖
  position : (j.state 0).1 = a.center.1
  velocity : ‖a.center.2 - (j.state 0).2‖ ≤ 8 * stateUnit
  basis_position : ∀ w, (j.basis 0 w).1 = (a.frame w).1
  basis_velocity : ∀ w, ‖(a.frame w).2 - (j.basis 0 w).2‖ ≤ 8 * 54 * matrixUnit * ‖w‖
  endpoint : j.state h = b.center
  terminal : ∀ w, j.basis h w = b.frame w

/-- Spatial estimates for the acceleration near the proposed arc. -/
structure Arc.Regular (j : Arc E) (A : E → E) (J : E → E → E) (h : ℝ) : Prop where
  continuous : ∀ u, ‖u‖ ≤ 1/1000 →
    ContinuousOn (fun t ↦ A ((j.state t).1 + u)) (Icc 0 h)
  lip : ∀ t ∈ Icc 0 h, ∀ u, ‖u‖ ≤ 1/1000 → ∀ v, ‖v‖ ≤ 1/1000 →
    ‖A ((j.state t).1 + u) - A ((j.state t).1 + v)‖ ≤ 8 * ‖u - v‖
  linear : ∀ t ∈ Icc 0 h, ∀ u v,
    ‖J (j.state t).1 u - J (j.state t).1 v‖ ≤ 8 * ‖u - v‖
  expansion : ∀ t ∈ Icc 0 h, ∀ u, ‖u‖ ≤ 1/1000 →
    ‖A ((j.state t).1 + u) - A (j.state t).1 - J (j.state t).1 u‖ ≤ 80 * ‖u‖^2

omit [NormedSpace ℝ E] in
theorem fst_le (z : E × E) : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
omit [NormedSpace ℝ E] in
theorem snd_le (z : E × E) : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _

variable {A : E → E} {J : E → E → E} {j : Arc E} {h : ℝ} {a b : Vertex E} {p : Budget}
variable {x : E × E}

theorem Vertex.Bounded.close (ha : a.Bounded p) (hp : p.Admissible)
    (hx : ‖a.coeff x‖ ≤ p.R) : ‖x - a.center‖ ≤ p.B * p.R := by
  calc
    ‖x - a.center‖ = ‖a.frame (a.coeff x)‖ := congrArg _ (a.reconstruct x).symm
    _ ≤ _ := (ha.forward _).trans (mul_le_mul_of_nonneg_left hx hp.b)

namespace Arc.Checked
variable (c : j.Checked A J a b p h)
include c

theorem initial_speed (hp : p.Admissible) (hx : ‖a.coeff x‖ ≤ p.R) :
    ‖x.2 - (j.state 0).2‖ ≤ p.B * p.R + 8 * stateUnit :=
  (norm_sub_le_norm_sub_add_norm_sub x.2 a.center.2 (j.state 0).2).trans
    (add_le_add ((snd_le _).trans (c.left.close hp hx)) c.velocity)

theorem initial_position (hp : p.Admissible) (hx : ‖a.coeff x‖ ≤ p.R) :
    ‖x.1 - (j.state 0).1‖ ≤ p.B * p.R := by
  rw [c.position]
  exact (fst_le (x - a.center)).trans (c.left.close hp hx)

theorem accel_le (reg : j.Regular A J h) (t : ℝ) (ht : t ∈ Icc 0 h) (u : E)
    (hu : ‖u‖ ≤ 1/1000) :
    ‖A ((j.state t).1 + u) - j.accel t‖ ≤ 8 * ‖u‖ + p.ε := by
  have v := reg.lip t ht u hu 0 (by rw [norm_zero]; norm_num)
  rw [add_zero,sub_zero] at v
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A (j.state t).1) _).trans
    (add_le_add v (c.residual t ht))

end Arc.Checked
end SS9
end
end
