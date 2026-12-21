/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Replay.Charges
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The uniform calculation allows an extra 2⁻¹¹⁰ in each state coordinate
and 2⁻⁵⁶ in each matrix entry at 4,000 junctions per direction. The
matrix norm costs at most twelve times the entry bound.
-/
public section
noncomputable section
namespace SJSUReplay.Ten
open SJSUAnalysis Finset

@[expose] def ticks : Nat := 40000000
@[expose] def firstRadius : ℝ := 11101/10^21
@[expose] def U (i : Nat) := (2*(1/2^160) : ℝ) + fee i (1/2^110)
@[expose] def V (i : Nat) := (24/2^96 : ℝ) + fee i (12/2^56)
@[expose] def price (u v : ℝ) :=
  delta 6 111000000 (2/10^36) (2/10^18) 1 u v firstRadius
@[expose] def ordinary := price (2*(1/2^160)) (24/2^96)
@[expose] def restart := price (2*(1/2^160)+1/2^110) (24/2^96+12/2^56)
@[expose] def cost (i : Nat) := price (U i) (V i)
@[expose] def radius (i : Nat) := majorant cost firstRadius i

theorem splitCost (i : Nat) : cost i = ordinary + fee i (restart-ordinary) := by
  unfold cost U V fee
  split
  · rw [add_sub_cancel]
    rfl
  · rw [add_zero,add_zero,add_zero]
    rfl

theorem total : ∑ i ∈ range ticks, cost i ≤ 9/10*firstRadius := by
  simp only [splitCost,sum_add_distrib,fee_total,sum_const,card_range,nsmul_eq_mul]
  norm_num [ticks,restart,ordinary,price,firstRadius,delta,forcing,ell]

theorem accumulation : Accumulation cost ticks firstRadius := by
  refine ⟨by norm_num [firstRadius],?_,total⟩
  intro i _
  have hu : 0 ≤ U i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
  have hv : 0 ≤ V i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
  unfold cost price delta forcing firstRadius
  positivity

theorem bound {i : Nat} (hi : i ≤ ticks) : 6*radius i ≤ 1/10^12 :=
  (mul_le_mul_of_nonneg_left (accumulation.cap hi) (by norm_num : (0:ℝ) ≤ 6)).trans
    (by norm_num [firstRadius])

theorem advance {i : Nat} (hi : i < ticks) :
    radius i + delta 6 111000000 (2/10^36) (2/10^18) 1 (U i) (V i) (radius i) ≤
      radius (i+1) := by
  unfold radius
  apply accumulation.advance (g := delta 6 111000000 (2/10^36) (2/10^18) 1 (U i) (V i)) hi
  · exact le_rfl
  intro s hs
  have hu : 0 ≤ U i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
  have hv : 0 ≤ V i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
  apply delta_scale _ _ _ _ _ hu hv _ hs
  all_goals norm_num [firstRadius]

end SJSUReplay.Ten
end
