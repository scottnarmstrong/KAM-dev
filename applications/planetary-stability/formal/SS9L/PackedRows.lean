/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.PackedLink
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Frame inequalities and the four endpoint checks
-/
@[expose] public section
noncomputable section
namespace SS9.Wide
open Coeff Bands

theorem error_formula (v : Node) (i : Label 3) :
    magnitude (discrepancy v.corner.P v.corner.F) i =
      (frameError v (Join.address i) : ℚ) / (coarse:ℚ)^2 := by
  change magnitude (eye 3 - matrixMul (Join.square v.inverse) (Join.square v.frame)) i = _
  rw [magnitude,frameError,Join.sumTo_cast,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have s : 0 < (coarse:ℚ)^2 := pow_pos (by exact_mod_cast coarse_pos) _
  rw [Pi.sub_apply,Pi.sub_apply,Join.product_formula,Int.natCast_natAbs,Int.cast_abs,
    Int.cast_sub,show Join.unit = coarse by rfl,← abs_of_pos s,← abs_div,abs_of_pos s]
  congr 1
  unfold eye
  simp only [← Fin.ext_iff,Equiv.apply_eq_iff_eq,sub_div,apply_ite Int.cast,
    Int.cast_pow,Int.cast_natCast,Int.cast_zero]
  split <;> simp only [div_self s.ne',zero_div]

theorem frame {v : Node}
    (test : ∀ i < 54, frameRow v i = true) :
    FrameTest v.corner (220/100) 650000000 := by
  have H (i : Label 3) := test (Join.address i).val (Join.address i).isLt
  simp only [frameRow,Bool.and_eq_true,decide_eq_true_eq] at H
  have u : (0:ℚ) < coarse := by exact_mod_cast coarse_pos
  constructor
  · norm_num [Node.corner]
  · norm_num [Node.corner]
  · intro i
    change magnitude (Join.square v.frame) i ≤ _
    rw [Join.mag_formula,div_le_div_iff₀ Join.unit_pos (by norm_num),mul_comm]
    exact_mod_cast (H i).1.1
  · intro i
    change magnitude (Join.square v.inverse) i ≤ 650000000*(1-6/10^6)
    rw [Join.mag_formula,div_le_iff₀ Join.unit_pos]
    have b : (Join.size v.inverse (Join.address i) : ℚ) ≤ 649995000*coarse := by
      exact_mod_cast (H i).1.2
    exact b.trans (mul_le_mul_of_nonneg_right (by norm_num) u.le)
  · intro i
    rw [error_formula]
    change _ ≤ (6:ℚ)/10^6
    rw [div_le_div_iff₀ (pow_pos u 2) (by norm_num),mul_comm]
    exact_mod_cast (H i).2

theorem link {p : Piece} {d : ℕ} (hd : 0 < d)
    {f : ℕ → ℕ → List ℤ} {v w : ℕ → ℤ}
    (conn : ∀ i < 9, ∀ a < 3, connection p.inv (f i a) v w (axis i a) = true) :
    JoinTest (fun i a ↦ poly p.width d (f i a)) p.width (8/d)
      (fun i ↦ (v (Join.address i):ℚ)/d) (fun i ↦ (w (Join.address i):ℚ)/d) := by
  have H (i : Fin 9) (a : Fin 3) := conn _ i.isLt _ a.isLt
  simp only [connection,Bool.and_eq_true,decide_eq_true_eq] at H
  have x (i : Fin 9) (a : Fin 3) : (Join.address (0,i,a)).val = axis i a := by
    simp [Join.address_apply,axis]
  have y (i : Fin 9) (a : Fin 3) : (Join.address (1,i,a)).val = axis i a + 27 := by
    simp [Join.address_apply,axis]
  constructor
  · intro i a
    rw [init,x,(H i a).1.1.1]
  · intro i a
    unfold speed
    rw [derivative_poly p.reciprocal,init,y,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg d : (0:ℚ) ≤ d),← Int.cast_sub,← Int.cast_abs,
      ← Int.natCast_natAbs]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (H i a).1.1.2)
      (by exact_mod_cast hd.le)
  · intro i a
    rw [finish p.pos_width,x,(H i a).1.2]
  · intro i a
    unfold speed
    rw [derivative_poly p.reciprocal,finish p.pos_width,y,(H i a).2]

end SS9.Wide
end
end
