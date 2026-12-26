/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.RowBounds
public import SS9Wide.InverseOK
public import SS9Wide.Uniform
public import SS9.JoinedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separate the initial datum from the error accumulated during propagation

The change acts on the accumulated increments and the initial rounding.
On the input perturbation we use the separately verified product.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Data SS9.Join

def shift (x₀ : State 3) : State 3 := scale (1/32) (x₀ - initial)

/-- A finite intersection of slabs in the physical initial data. -/
structure Window (x₀ : State 3) (a b : ℝ) : Prop where
  start : ‖act proposed (shift x₀)‖ ≤ a
  total : ‖act Later.data.total (shift x₀)‖ ≤ b

theorem uniform_window {x₀ : State 3} {ρ : ℝ} (box : ‖x₀ - initial‖ ≤ ρ) :
    Window x₀ (17490471 * ρ) (171654111 * ρ) := by
  have pos := div_nonneg ((norm_nonneg _).trans box) (by norm_num : (0:ℝ) ≤ 32)
  have input : InBox uniform (ρ / 32) (shift x₀) := physical_box box
  have total : SS9Wide.Verified (weightedTest Later.data.total uniform 5492931552) 0 54 :=
    uniform_total
  constructor
  · exact (weighted_action uniform_inverse pos input).trans (le_of_eq (by push_cast; ring))
  · exact (weighted_action total pos input).trans (le_of_eq (by push_cast; ring))

theorem inverse_valid (w : State 3) :
    ‖w - act proposed (act Later.first w)‖ ≤ 1/10^20 * ‖w‖ := by
  refine inverse_residual (fun i hi ↦ ?_) w
  exact of_decide_eq_true (inverse_ok.get (Nat.zero_le i) hi)

def entry (a : ℝ) : ℝ := a / (1 - 1/10^20) + 650000000 * stateUnit

def handoff (a b δ : ℝ) : ℝ :=
  467 * (δ + 650000000 * stateUnit) + ((2/10^11 + 1/10^20) * (a / (1 - 1/10^20)) + b)

section
variable {u v w : Join.Node} {x₀ : State 3} {a b : ℝ}
variable (att : Attached Later.data u v w)
variable (win : Window x₀ a b)
include att win

theorem ideal :
    ‖u.frame.symm (shift x₀)‖ ≤ a / (1 - 1/10^20) := by
  let c := u.frame.symm (shift x₀)
  have hc : act Later.first c = shift x₀ :=
    (att.start c).symm.trans (u.frame.apply_symm_apply _)
  have er := inverse_valid c
  rw [hc] at er
  have eq := (norm_le_norm_sub_add c _).trans (add_le_add er win.start)
  change ‖c‖ ≤ _
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1 - 1/10^20)]
  linarith only [eq]

theorem through
    (back : ∀ z, ‖w.frame.symm z‖ ≤ 2000000000 * ‖z‖) :
    ‖w.frame.symm (v.frame (u.frame.symm (shift x₀)))‖ ≤
      (2/10^11 + 1/10^20) * (a / (1 - 1/10^20)) + b := by
  let c := u.frame.symm (shift x₀)
  have hc : act Later.data.start c = shift x₀ :=
    (att.start c).symm.trans (u.frame.apply_symm_apply _)
  have er := action_error Later.data_verified.norms.second c
  rw [hc,norm_sub_rev] at er
  have u₁ := (norm_le_norm_sub_add (act Later.data.change c) _).trans
    (add_le_add er win.total)
  have u₂ := att.change_error Later.data_verified.norms back c
  have ec : ‖c‖ ≤ a / (1 - 1/10^20) := ideal att win
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add u₂ u₁).trans (by linarith only [ec]))

variable (center : u.center = stored)
variable (zero_back : ∀ z, ‖u.frame.symm z‖ ≤ 650000000 * ‖z‖)

omit att win in
theorem grid_error (center : u.center = stored)
    (zero_back : ∀ z, ‖u.frame.symm z‖ ≤ 650000000 * ‖z‖) (x₀ : State 3) :
    ‖u.coeff (scale (1/32) x₀) - u.frame.symm (shift x₀)‖ ≤ 650000000 * stateUnit := by
  have sub : shift x₀ = scale (1/32) x₀ - epoch := by
    rw [← show scale (1/32) initial = epoch by simp [scale,initial,smul_smul]]
    simp [shift,scale,smul_sub]
  rw [Vertex.coeff,← map_sub,sub,center,sub_sub_sub_cancel_left]
  exact (zero_back _).trans (mul_le_mul_of_nonneg_left rounding (by norm_num))

include center zero_back

theorem opening : ‖u.coeff (scale (1/32) x₀)‖ ≤ entry a := by
  unfold entry
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (grid_error center zero_back x₀) (ideal att win))

theorem crossing (back : ∀ z, ‖w.frame.symm z‖ ≤ 2000000000 * ‖z‖)
    {δ : ℝ} {y : State 3}
    (inc : ‖v.coeff y - u.coeff (scale (1/32) x₀)‖ ≤ δ) :
    ‖w.coeff y‖ ≤ handoff a b δ := by
  let c := u.frame.symm (shift x₀)
  have eq : w.coeff y = w.frame.symm (v.frame (v.coeff y - c)) +
      w.frame.symm (v.frame c) := by
    rw [← map_add, ← map_add,sub_add_cancel,v.reconstruct,att.center]
    rfl
  have drift : ‖v.coeff y - c‖ ≤ δ + 650000000 * stateUnit :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add inc (grid_error center zero_back _))
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add
    ((att.change_bound Later.data_verified.norms back _).trans
      (mul_le_mul_of_nonneg_left drift (by norm_num))) (through att win back))
end
end SS9Wide
end
end
