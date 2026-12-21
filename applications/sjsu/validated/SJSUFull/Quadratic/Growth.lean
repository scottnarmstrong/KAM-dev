/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Block
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every interpolated step satisfies the original scalar inequalities. -/

public section
noncomputable section
namespace SJSUQuadratic.Finite.Block
open Scalar
variable {a : Block} {x y : Node} {r : ℚ} {i : ℕ}

theorem difference (a : Block) (r : ℚ) (i : ℕ) :
    a.point r (i+1)-a.point r i = a.inc r := by
  simp only [point,Nat.cast_succ,add_mul,one_mul]
  rw [← add_assoc,add_sub_cancel_left]

theorem Valid.step (h : a.Valid r) (hx : x.Test) (hy : y.Test)
    (fx : a.fits x) (fy : a.fits y) (hi : i < a.steps) :
    Scalar.Test x y (a.point r i) (a.point r (i+1)) a.stop := by
  have hb : 0 ≤ x.B := by unfold Node.B; positivity
  have hc : 0 ≤ y.C := by unfold Node.C; positivity
  have hr := h.nonnegative.trans h.increase
  have hm := size_mono hb hr fx.1 fx.2.2
  have hd := cost_mono hb hx.nonneg hr fx.1 fx.2.2
  have ht := (add_le_add hm (div_le_div_of_nonneg_right hd (by norm_num))).trans h.distance
  have hl : rate y a.stop ≤ a.factor := by
    exact mul_le_mul fy.2.1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left fy.2.2 (by norm_num)) hr)
      (mul_nonneg (mul_nonneg (by norm_num) hy.nonneg) hr) (hc.trans fy.2.1)
  refine ⟨le_trans (h.vertex hx fx hi.le) (by norm_num),h.mono (Nat.le_succ i),
    (h.range hi).2,?_,hl.trans_lt h.contraction,?_,ht⟩
  · exact (le_add_of_nonneg_right
      (div_nonneg (cost_pos hb hx.nonneg hr) (by norm_num))).trans ht
  rw [difference]
  exact (mul_le_mul fy.2.1 (jump_mono hb hx.nonneg hr fx.1 fx.2.2)
    (jump_pos hb hx.nonneg hr) (hc.trans fy.2.1)).trans
    (h.increment.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hl 1) h.nonneg))

end SJSUQuadratic.Finite.Block
end
