/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.AbsoluteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sum-of-absolute-values estimates at the epoch and at the rebase
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Data SS9.Join

def entrySum (a c : ℝ) : ℝ :=
  54 * (650000000 * stateUnit) + (54 * (1/10^20 * (a / (1 - 1/10^20))) + c)

def handoffSum (a d δ : ℝ) : ℝ :=
  (54 * (2/10^11 * (δ + 650000000 * stateUnit)) + 4174 * (δ + 650000000 * stateUnit)) +
    (54 * (2/10^11 * (a / (1 - 1/10^20))) +
      (54 * (1/10^20 * (a / (1 - 1/10^20))) + d))

variable {u v w : Join.Node} {x₀ : State 3} {a b c d : ℝ}
variable (att : Attached Later.data u v w)
variable (win : Windows x₀ a b c d)
variable (center : u.center = stored)
variable (zero_back : ∀ z, ‖u.frame.symm z‖ ≤ 650000000 * ‖z‖)
variable (back : ∀ z, ‖w.frame.symm z‖ ≤ 2000000000 * ‖z‖)
include att win

theorem starting_sum :
    totalSize (u.frame.symm (shift x₀)) ≤ 54 * (1/10^20 * (a / (1 - 1/10^20))) + c := by
  let f := u.frame.symm (shift x₀)
  have hc : act Later.first f = shift x₀ :=
    (att.start f).symm.trans (u.frame.apply_symm_apply _)
  have er := inverse_valid f
  rw [hc] at er
  have eq := er.trans (mul_le_mul_of_nonneg_left (ideal att win.toWindow) (by norm_num))
  exact (total_gap eq).trans (add_le_add le_rfl win.startSum)

include center zero_back in
theorem opening_sum : totalSize (u.coeff (scale (1/32) x₀)) ≤ entrySum a c :=
  (total_gap (grid_error center zero_back x₀)).trans (add_le_add le_rfl (starting_sum att win))

include back in
theorem through_sum :
    totalSize (w.frame.symm (v.frame (u.frame.symm (shift x₀)))) ≤
      54 * (2/10^11 * (a / (1 - 1/10^20))) +
        (54 * (1/10^20 * (a / (1 - 1/10^20))) + d) := by
  let f := u.frame.symm (shift x₀)
  have hc : act Later.data.start f = shift x₀ :=
    (att.start f).symm.trans (u.frame.apply_symm_apply _)
  have er := action_error Later.data_verified.norms.second f
  rw [hc,norm_sub_rev] at er
  have h := ideal att win.toWindow
  have eq := er.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have link := (total_gap eq).trans (add_le_add le_rfl win.totalSum)
  have res := (att.change_error Later.data_verified.norms back f).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))
  exact (total_gap res).trans (add_le_add le_rfl link)

include center zero_back back in
theorem crossing_sum {δ : ℝ} {y : State 3}
    (inc : ‖v.coeff y - u.coeff (scale (1/32) x₀)‖ ≤ δ) :
    totalSize (w.coeff y) ≤ handoffSum a d δ := by
  let f := u.frame.symm (shift x₀)
  have eq : w.coeff y = w.frame.symm (v.frame (v.coeff y - f)) +
      w.frame.symm (v.frame f) := by
    rw [← map_add, ← map_add,sub_add_cancel,v.reconstruct,att.center]
    rfl
  have drift : ‖v.coeff y - f‖ ≤ δ + 650000000 * stateUnit :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add inc (grid_error center zero_back _))
  have res := (att.change_error Later.data_verified.norms back (v.coeff y - f)).trans
    (mul_le_mul_of_nonneg_left drift (by norm_num))
  have upper := (change_total (v.coeff y - f)).trans
    (mul_le_mul_of_nonneg_left drift (by norm_num))
  rw [eq]
  exact (total_add _ _).trans (add_le_add
    ((total_gap res).trans (add_le_add le_rfl upper)) (through_sum att win back))

end SS9Wide
end
end
