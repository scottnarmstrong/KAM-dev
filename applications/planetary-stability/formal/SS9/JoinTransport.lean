/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.JoinRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transport of the initial perturbation through a change of basis

Write a moving coordinate as the initial vector plus the accumulated
increments. The large norm of the change acts on these increments. For
the initial vector we estimate the product of the change and the inverse
of the very first frame before taking an operator norm.
-/

@[expose] public section
noncomputable section
namespace SS9.Join
open Coeff

def act (A : Rows) := readMap (square A)

theorem action_bound {A : Rows} {r : ℚ} (hr : 0 ≤ r)
    (test : ∀ i, magnitude (square A) i ≤ r) (z : State 3) :
    ‖act A z‖ ≤ (r:ℝ) * ‖z‖ := by
  apply read_bound (by exact_mod_cast hr : (0:ℝ) ≤ r)
  intro i
  exact_mod_cast test i

theorem action_error {A B C : Rows}
    (test : ∀ i, magnitude (matrixMul (square A) (square B) - square C) i ≤ 1/10^20)
    (z : State 3) :
    ‖act A (act B z) - act C z‖ ≤ 1/10^20 * ‖z‖ := by
  apply phase_bound (mul_nonneg (by norm_num) (norm_nonneg _))
  intro i
  unfold act
  rw [pick_sub,← read_product,← read_difference]
  refine (row_bound _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h := (Rat.cast_le (K := ℝ)).mpr (test i)
  norm_num at h ⊢
  exact h

abbrev Node := Vertex (Configuration 3)

/-- The three supplied frames and the unchanged centre at the new epoch. -/
structure Attached (d : Transfer) (u v w : Node) : Prop where
  start : ∀ x, u.frame x = act d.start x
  last : ∀ x, v.frame x = act d.last x
  next : ∀ x, w.frame x = act d.next x
  center : v.center = w.center

namespace Attached
variable {d : Transfer} {u v w : Node}
variable (att : Attached d u v w) (norms : Norms d)
variable (back : ∀ x, ‖w.frame.symm x‖ ≤ 2000000000 * ‖x‖)
include att norms back

theorem change_error (b : State 3) :
    ‖w.frame.symm (v.frame b) - act d.change b‖ ≤ 2/10^11 * ‖b‖ := by
  have residual : ‖v.frame b - w.frame (act d.change b)‖ ≤ 1/10^20 * ‖b‖ := by
    rw [norm_sub_rev,att.next,att.last]
    exact action_error norms.first b
  have eq : w.frame.symm (v.frame b - w.frame (act d.change b)) =
      w.frame.symm (v.frame b) - act d.change b := by rw [map_sub,w.frame.symm_apply_apply]
  rw [← eq]
  exact (back _).trans (by linarith only [residual])

theorem change_bound (b : State 3) :
    ‖w.frame.symm (v.frame b)‖ ≤ 467 * ‖b‖ := by
  have h := action_bound (by norm_num) norms.change b
  norm_num at h
  exact (norm_le_norm_sub_add _ (act d.change b)).trans
    (by linarith only [h, att.change_error norms back b, norm_nonneg b])

variable (zero_back : ∀ x, ‖u.frame.symm x‖ ≤ 80000000 * ‖x‖)
include zero_back

theorem initial_bound (a : State 3) :
    ‖w.frame.symm (v.frame (u.frame.symm a))‖ ≤ 492000001 * ‖a‖ := by
  have h := action_bound (by norm_num) norms.total a
  norm_num at h
  have residual := action_error norms.second (u.frame.symm a)
  have hs : act d.start (u.frame.symm a) = a :=
    (att.start (u.frame.symm a)).symm.trans (u.frame.apply_symm_apply a)
  simp only [hs] at residual
  rw [norm_sub_rev] at residual
  have v₁ := (norm_le_norm_sub_add (act d.change (u.frame.symm a)) (act d.total a)).trans
    (add_le_add residual h)
  exact (norm_le_norm_sub_add _ (act d.change (u.frame.symm a))).trans
    (by linarith only [v₁,att.change_error norms back (u.frame.symm a),zero_back a,norm_nonneg a])

theorem bound (x y : State 3) :
    ‖w.coeff y‖ ≤ 467 * ‖v.coeff y - u.coeff x‖ + 492000001 * ‖x - u.center‖ := by
  have eq : w.coeff y =
      w.frame.symm (v.frame (v.coeff y - u.coeff x)) + w.frame.symm (v.frame (u.coeff x)) := by
    rw [← map_add, ← map_add,sub_add_cancel,v.reconstruct,att.center]
    rfl
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add (att.change_bound norms back _)
    (att.initial_bound norms back zero_back _))

end Attached
end SS9.Join
end
end
