/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Endpoint
public import SS9Wide.Rate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# New single-step estimates for the existing pointwise residual checks

The decomposition follows SS9.Transport. Interpolate the actual position
error between the two certified endpoints, then use a polynomial bound
for the remainder after subtracting the first variation.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Million Set

def chord (p : Budget) : ℝ := (p.B * (p.R + (1/4) * p.rate) + p.ε/128)/(15/16)
def source (p : Budget) (V : ℝ) : ℝ := p.ε + V + 80 * (chord p)^2
def localRate (p : Budget) (V : ℝ) : ℝ := p.C * (25/23 * source p V + 10 * p.joinError)

theorem source_nonneg {p : Budget} {V : ℝ} (hp : p.Admissible) (hv : 0 ≤ V) :
    0 ≤ source p V :=
  add_nonneg (add_nonneg hp.eps hv) (mul_nonneg (by norm_num) (sq_nonneg _))

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E → E} {J : E → E → E} {j : Arc E} {h : ℝ} {a b : Vertex E} {p : Budget}
variable {x₀ : E × E} {x : ℝ → E × E}
variable (c : j.Checked A J a b p h)
include c

theorem interpolate_step (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖(x t).1 - (j.state t).1‖ ≤ chord p := by
  let z := fun s ↦ x s - j.state s
  let f := fun s ↦ A (x s).1 - j.accel s
  have der (s : ℝ) (hs : s ∈ Icc 0 h) :
      HasDerivWithinAt z ((z s).2, f s) (Icc 0 h) s :=
    (hx.2 s hs).sub (c.state_deriv s hs)
  let R := p.B * (p.R + (1/4) * p.rate)
  have init : ‖(z 0).1‖ ≤ R := by
    have grow : p.R ≤ p.R + (1/4) * p.rate :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (Budget.rate_nonneg hp))
    simp only [z,hx.1,Prod.fst_sub]
    exact (c.initial_position hp h₀).trans (mul_le_mul_of_nonneg_left grow hp.b)
  have last : ‖(z h).1‖ ≤ R := by
    have fwd := c.right.forward (b.coeff (x h))
    rw [b.reconstruct] at fwd
    have endcap := (c.advance hp reg h₀ hx).trans (add_le_add h₀
      (mul_le_mul_of_nonneg_right c.duration.2 (Budget.rate_nonneg hp)))
    simp only [z,c.endpoint]
    exact (fst_le _).trans (fwd.trans (mul_le_mul_of_nonneg_left endcap hp.b))
  have size (s : ℝ) (hs : s ∈ Icc 0 h) : ‖f s‖ ≤ 8*‖(z s).1‖ + p.ε := by
    have d := c.accel_le reg s hs _ (c.position_error_le hp reg h₀ hx hs)
    rw [add_sub_cancel] at d
    exact d
  exact interpolate_lip (z := fun s ↦ (z s).1) (v := fun s ↦ (z s).2) (a := f) c.duration
    (fun s hs ↦ (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (der s hs))
    (fun s hs ↦ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (der s hs))
    init last size ht

variable {V : ℝ}
variable (variation : ∀ t ∈ Icc 0 h,
  ‖J (j.state t).1 (j.basis t (a.coeff x₀)).1 - j.second t (a.coeff x₀)‖ ≤ V)
include variation

private theorem remainder_le (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x)
    (s : ℝ) (hs : s ∈ Icc 0 h) :
    ‖A (x s).1 - j.accel s - j.second s (a.coeff x₀)‖ ≤
      8 * ‖(x s).1 - (j.state s).1 - (j.basis s (a.coeff x₀)).1‖ + source p V := by
  let w := a.coeff x₀
  let v := (j.state s).1
  let y := (j.basis s w).1
  let u := (x s).1 - v
  have e₁ := reg.linear s hs u y
  have e₂ := c.residual s hs
  have e₃ := variation s hs
  have e₄ := (reg.expansion s hs u (c.position_error_le hp reg h₀ hx hs)).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg u) (interpolate_step c hp reg h₀ hx hs) 2)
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
    ‖x h - b.center - b.frame (a.coeff x₀)‖ ≤ h * (25/23 * source p V + 10 * p.joinError) := by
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
  have start : (0:ℝ) ∈ Icc 0 h := ⟨le_rfl, (by norm_num : (0:ℝ) ≤ 1/8).trans c.duration.1⟩
  have cap := (norm_nonneg _).trans (variation 0 start)
  have q := Endpoint.bound c.duration der pos vel (source_nonneg hp cap)
    (remainder_le c variation hp reg h₀ hx)
  simpa only [z, c.endpoint, c.terminal] using q

/-- Bound the vector increment before estimating the new radius. -/
theorem improved_increment (hp : p.Admissible) (reg : j.Regular A J h)
    (h₀ : ‖a.coeff x₀‖ ≤ p.R) (hx : Solves (field A) x₀ h x) :
    ‖b.coeff (x h) - a.coeff x₀‖ ≤ h * localRate p V := by
  have q := (c.right.backward _).trans (mul_le_mul_of_nonneg_left
    (boundary_error c variation hp reg h₀ hx) hp.c)
  rw [map_sub, LinearEquiv.symm_apply_apply] at q
  exact q.trans (le_of_eq (by unfold localRate; ring))

end

def tightReach (r : ℝ) : ℝ := 235/100 * r + 1/10^28

theorem chord_cap {r : ℝ} (hr : r ∈ Icc 0 ceiling) :
    chord (budget.resize r) ≤ tightReach r := by
  have sq := mul_le_mul_of_nonneg_right hr.2 hr.1
  norm_num [chord,Budget.resize,budget,Budget.rate,Budget.forcing,Budget.reach,
    Budget.joinError,stateUnit,matrixUnit,tightReach,ceiling] at sq ⊢
  linarith only [sq,hr.1]

def charge (r V : ℝ) : ℝ := budget.C *
  (25/23*(budget.ε + V + 80*(tightReach r)^2) + 10*(budget.resize r).joinError)

theorem charge_step {r h V : ℝ} {u v : Join.Node} {j : Arc (Configuration 3)}
    {z : State 3} {x : ℝ → State 3} (hr : r ∈ Icc 0 ceiling)
    (c : j.Checked Grav Jac u v budget h) (reg : j.Regular Grav Jac h)
    (init : ‖u.coeff z‖ ≤ r) (sol : Solves (field Grav) z h x)
    (variation : ∀ t ∈ Icc 0 h,
      ‖Jac (j.state t).1 (j.basis t (u.coeff z)).1 - j.second t (u.coeff z)‖ ≤ V) :
    ‖v.coeff (x h) - u.coeff z‖ ≤ h * charge r V := by
  have ad := SS9Wide.admissible hr
  have grow := improved_increment (c.resize r) variation ad reg init sol
  have pos : 0 ≤ chord (budget.resize r) := by
    have d := interpolate_step (c.resize r) ad reg init sol
      (show (0:ℝ) ∈ Icc 0 h from ⟨le_rfl, (by norm_num : (0:ℝ) ≤ 1/8).trans c.duration.1⟩)
    exact (norm_nonneg _).trans d
  refine grow.trans (mul_le_mul_of_nonneg_left ?_
    ((by norm_num : (0:ℝ) ≤ 1/8).trans c.duration.1))
  have mono := pow_le_pow_left₀ pos (chord_cap hr) 2
  unfold localRate source charge
  refine mul_le_mul_of_nonneg_left ?_ Million.admissible.c
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left mono (by norm_num))) (by norm_num)) le_rfl

def tightCost (r : ℝ) : ℝ := charge r (budget.D*r)

theorem tightRate : Rate tightCost := by
  intro r h u v j z x hr c reg init sol
  exact charge_step hr c reg init sol (fun t ht ↦ (c.variation t ht _).trans
    (mul_le_mul_of_nonneg_left init Million.admissible.linear))

end SS9Wide
end
end
