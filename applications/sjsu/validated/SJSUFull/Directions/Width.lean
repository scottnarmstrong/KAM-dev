/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Directions.Coordinates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
One concrete corner of the parallelotope. Its second position coordinate
for Saturn differs from the original center by more than 7.5 × 10⁻¹⁵ AU.
The other positions and velocities must be varied with it.
-/

public section
noncomputable section
namespace SJSUDirections
open SJSUPacked SJSUAnalysis.PlanarModel

@[expose] def corner (row : Idx → ℤ) := vec fun j =>
  if row (order.symm j) < 0 then (-1:ℝ) else 1

theorem corner_entry (row : Idx → ℤ) (i : Idx) :
    pick (corner row) i = if row i < 0 then -1 else 1 := by
  rw [corner,pick_vec,Equiv.symm_apply_apply]

theorem corner_bound (row : Idx → ℤ) : ‖corner row‖ ≤ 1 := by
  apply phase_bound (by norm_num)
  intro i
  rw [corner_entry]
  split <;> norm_num

theorem at_corner (F : MatrixI) (i : Idx) :
    pick (readMap F 100 (corner (F i))) i = (magnitude F i:ℝ) / 2^100 := by
  rw [read_row,magnitude,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [corner_entry,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  by_cases h : F i j < 0
  · rw [ite_eq_left h,abs_of_neg (by exact_mod_cast h : (F i j:ℝ) < 0),neg_one_mul,neg_div]
  rw [ite_eq_right h,abs_of_nonneg (by exact_mod_cast not_lt.mp h : 0 ≤ (F i j:ℝ)),one_mul]

@[expose] def saturnY : Idx := (0,1,1)

@[expose] def witness : Phase := corner (SJSUTaylor.matrix coefficients saturnY)

theorem width : 75/10^16 < (shift witness).1 1 1 := by
  have hn : SJSUReplay.norm (SJSUTaylor.matrix coefficients saturnY) =
      9521745718079779 := by decide +kernel
  change 75/10^16 < pick (readMap (SJSUTaylor.matrix coefficients) 100
    (corner (SJSUTaylor.matrix coefficients saturnY))) saturnY
  rw [at_corner,← SJSUReplay.norm_eq,hn]
  norm_num

theorem beyond :
    region (center + shift witness) ∧ 75/10^16 < ‖center + shift witness - center‖ := by
  refine ⟨parallelotope (corner_bound _),?_⟩
  rw [add_sub_cancel_left]
  exact width.trans_le ((le_abs_self _).trans (pick_bound _ saturnY))

end SJSUDirections
end
