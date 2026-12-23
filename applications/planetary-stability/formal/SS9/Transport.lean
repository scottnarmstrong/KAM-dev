/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.LocalExistence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transport through a variable-length step

Subtract the transported first variation from the discrepancy. The remaining
forcing is quadratic in the position error apart from the two observed defects.
The frame at the right endpoint is shared with the next arc.
-/

public section
noncomputable section
namespace SS9.Arc.Checked
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E → E} {J : E → E → E} {j : Arc E} {h : ℝ} {a b : Vertex E} {p : Budget}
variable {x₀ : E × E} {x : ℝ → E × E}
variable (c : j.Checked A J a b p h)
include c

theorem reach_le (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x)
    {t : ℝ} (ht : t ∈ Icc 0 h) : ‖(x t).1 - (j.state t).1‖ ≤ p.reach := by
  let z := fun s ↦ x s - j.state s
  let f := fun s ↦ A (x s).1 - j.accel s
  have der (s : ℝ) (hs : s ∈ Icc 0 h) :
      HasDerivWithinAt z ((z s).2, f s) (Icc 0 h) s :=
    (hx.2 s hs).sub (c.state_deriv s hs)
  have init : ‖(z 0).1‖ ≤ p.B * p.R := by
    simpa only [z, hx.1, Prod.fst_sub] using c.initial_position hp h₀
  have speed : ‖(z 0).2‖ ≤ p.B * p.R + 8 * stateUnit := by
    simpa only [z, hx.1, Prod.snd_sub] using c.initial_speed hp h₀
  have size (s : ℝ) (hs : s ∈ Icc 0 h) : ‖f s‖ ≤ 8*‖(z s).1‖ + p.ε := by
    have d := c.accel_le reg s hs _ (c.position_error_le hp reg h₀ hx hs)
    rw [add_sub_cancel] at d
    exact d
  have q := second_order_le (z := fun s ↦ (z s).1) (v := fun s ↦ (z s).2) (a := f) c.duration
    (fun s hs ↦ (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (der s hs))
    (fun s hs ↦ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (der s hs))
    init speed hp.eps size t ht
  exact q.1.trans (le_of_eq (by unfold Budget.reach; ring))

private theorem remainder_le (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x)
    (s : ℝ) (hs : s ∈ Icc 0 h) :
    ‖A (x s).1 - j.accel s - j.second s (a.coeff x₀)‖ ≤
      8 * ‖(x s).1 - (j.state s).1 - (j.basis s (a.coeff x₀)).1‖ + p.forcing := by
  let w := a.coeff x₀
  let v := (j.state s).1
  let y := (j.basis s w).1
  let u := (x s).1 - v
  have e₁ := reg.linear s hs u y
  have e₂ := c.residual s hs
  have e₃ := (c.variation s hs w).trans (mul_le_mul_of_nonneg_left h₀ hp.linear)
  have e₄ := (reg.expansion s hs u (c.position_error_le hp reg h₀ hx hs)).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg u) (c.reach_le hp reg h₀ hx hs) 2)
      (by norm_num : (0:ℝ) ≤ 80))
  have eq : A (x s).1 - j.accel s - j.second s w =
      (J v u - J v y) + ((A v - j.accel s) + (J v y - j.second s w) +
        (A (v+u) - A v - J v u)) := by
    rw [show v + u = (x s).1 from add_sub_cancel _ _]
    abel
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add e₁ ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add e₂ e₃)) e₄)))

private theorem boundary_error (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x) :
    ‖x h - b.center - b.frame (a.coeff x₀)‖ ≤ h * ((p.forcing + 8*p.joinError)/(3/4)) := by
  let w := a.coeff x₀
  let z := fun s ↦ x s - j.state s - j.basis s w
  let f := fun s ↦ A (x s).1 - j.accel s - j.second s w
  have der (s : ℝ) (hs : s ∈ Icc 0 h) :
      HasDerivWithinAt z ((z s).2, f s) (Icc 0 h) s :=
    ((hx.2 s hs).sub (c.state_deriv s hs)).sub (c.basis_deriv s hs w)
  have eq : a.frame w = x₀ - a.center := a.reconstruct x₀
  have pos : (z 0).1 = 0 := by
    dsimp only [z, Prod.fst_sub]
    rw [hx.1, c.position, c.basis_position, eq, Prod.fst_sub, sub_self]
  have vel : ‖(z 0).2‖ ≤ p.joinError := by
    have split : (z 0).2 =
        (a.center.2 - (j.state 0).2) + ((a.frame w).2 - (j.basis 0 w).2) := by
      dsimp only [z, Prod.snd_sub]
      rw [hx.1, eq, Prod.snd_sub]
      abel
    rw [split]
    exact (norm_add_le _ _).trans (add_le_add c.velocity ((c.basis_velocity w).trans
      (mul_le_mul_of_nonneg_left h₀ (mul_nonneg (by norm_num) Budget.matrix_nonneg))))
  have q := endpoint_le c.duration der pos vel (Budget.forcing_nonneg hp)
    (c.remainder_le hp reg h₀ hx)
  simpa only [z, c.endpoint, c.terminal] using q

/-- Bound the vector increment before estimating the new radius. -/
theorem increment (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x) :
    ‖b.coeff (x h) - a.coeff x₀‖ ≤ h * p.rate := by
  have q := (c.right.backward _).trans (mul_le_mul_of_nonneg_left
    (c.boundary_error hp reg h₀ hx) hp.c)
  rw [map_sub, LinearEquiv.symm_apply_apply] at q
  exact q.trans (le_of_eq (by unfold Budget.rate; ring))

/-- The estimate in moving coordinates. The old discrepancy appears with
coefficient one, even when the frame has a large inverse. -/
theorem advance (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x) :
    ‖b.coeff (x h)‖ ≤ ‖a.coeff x₀‖ + h * p.rate := by
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (c.increment hp reg h₀ hx) _)

end SS9.Arc.Checked
end
end
