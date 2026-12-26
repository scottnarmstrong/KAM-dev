/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparing one-step increments with scalar envelopes
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Million Set

def Rate (f : ℝ → ℝ) :=
  ∀ {r h : ℝ} {a b : Join.Node} {j : Arc (Configuration 3)}
    {z : State 3} {x : ℝ → State 3},
    r ∈ Icc 0 ceiling → j.Checked Grav Jac a b budget h → j.Regular Grav Jac h →
    ‖a.coeff z‖ ≤ r → Solves (field Grav) z h x →
    ‖b.coeff (x h) - a.coeff z‖ ≤ h * f r

def affine (a d : ℝ) (t : ℝ) := a + t * d

variable {f : ℝ → ℝ} {a d R T : ℝ} {b : Barrier}

theorem Rate.linear (hf : Rate f) (pos : 0 ≤ a) (slope : 0 ≤ d)
    (room : a + T * d ≤ R) (cap : R ∈ Icc 0 ceiling) (pay : f R ≤ d) :
    Envelope (affine a d) T := by
  have within (t : ℝ) (ht : t ∈ Icc 0 T) : affine a d t ≤ R :=
    (add_le_add_right (mul_le_mul_of_nonneg_right ht.2 slope) _).trans room
  constructor
  · intro t ht
    exact ⟨add_nonneg pos (mul_nonneg ht.1 slope),(within t ht).trans cap.2⟩
  · intro t h u v j z x ht fin c reg init sol
    have dur : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1/8).trans c.duration.1
    have hi := within t ⟨ht, (le_add_of_nonneg_right dur).trans fin⟩
    exact (hf cap c reg (init.trans hi) sol).trans
      ((mul_le_mul_of_nonneg_left pay dur).trans (le_of_eq (by unfold affine; ring)))

theorem Rate.reciprocal (hf : Rate f) (fits : b.Fits T ceiling)
    (governs : ∀ r ∈ Icc 0 ceiling, f r ≤ b.g*(r+b.d)^2) :
    Envelope b.radius T := by
  refine ⟨fun _ h ↦ fits.range h,?_⟩
  intro t h u v j z x ht fin c reg init sol
  have dur : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1/8).trans c.duration.1
  have grow := le_add_of_nonneg_right (a := t) dur
  have top := fits.range (t := t+h) ⟨ht.trans grow,fin⟩
  have inc := hf top c reg (init.trans (fits.mono grow fin)) sol
  have step := fits.step grow fin (by rw [add_sub_cancel_left]; exact c.duration.2)
  rw [add_sub_cancel_left] at step
  exact inc.trans ((mul_le_mul_of_nonneg_left (governs _ top) dur).trans
    (le_sub_iff_add_le'.mpr step))

end SS9Wide
end
end
