/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.TenBillion
public import SJSUFull.Replay.Charges
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Extra allowances at the last tick of every 2,500-year block. The test
includes the final endpoint. This charges at most 4,000,000 large joins per direction.
-/

public section
noncomputable section
namespace SJSULong.TenBillion.Pieces
open SJSUAnalysis Finset
open SJSUReplay (fee fee_total)

@[expose] def ticks : ℕ := 40000000000
@[expose] def R : ℝ := 10101/10^27
@[expose] def positionBits (i : ℕ) := if (i+1)%10000 = 0 then 144 else 224
@[expose] def frameBits (i : ℕ) := if (i+1)%10000 = 0 then 69 else 104
@[expose] def U (i : ℕ) : ℝ := 2/2^(positionBits i)
@[expose] def V (i : ℕ) : ℝ := 24/2^(frameBits i)
@[expose] def price (U V : ℝ) :=
  delta 6 101000000000 (522/10^48) (767/10^25) 1 U V R

@[expose] def ordinary := price (2/2^224) (24/2^104)
@[expose] def restart := price (2/2^144) (24/2^69)
@[expose] def cost (i : ℕ) := price (U i) (V i)
@[expose] def radius (i : ℕ) := majorant cost R i

theorem inverse : InvertibleTest 100000000000 (1/2^12) (18/2^60) 101000000000 := by
  constructor <;> norm_num

theorem splitCost (i : ℕ) : cost i = ordinary + fee i (restart-ordinary) := by
  unfold cost U V positionBits frameBits fee
  split
  · rw [add_sub_cancel]
    rfl
  · rw [add_zero]
    rfl

theorem margin : ∑ i ∈ range ticks, cost i ≤ 854776/10^6*R := by
  simp only [splitCost,sum_add_distrib,fee_total,sum_const,card_range,nsmul_eq_mul]
  norm_num [ticks,restart,ordinary,price,R,delta,forcing,ell]

theorem total : ∑ i ∈ range ticks, cost i ≤ 9/10*R :=
  margin.trans (by norm_num [R])

theorem accumulation : Accumulation cost ticks R := by
  refine ⟨by norm_num [R],?_,total⟩
  intro i _
  unfold cost price delta forcing R U V
  positivity

theorem bound {i : ℕ} (hi : i ≤ ticks) : 6*radius i ≤ 1/10^12 :=
  (mul_le_mul_of_nonneg_left (accumulation.cap hi) (by norm_num : (0:ℝ) ≤ 6)).trans
    (by norm_num [R])

theorem advance {i : ℕ} (hi : i < ticks) :
    radius i + delta 6 101000000000 (522/10^48) (767/10^25) 1 (U i) (V i)
      (radius i) ≤
      radius (i+1) := by
  unfold radius
  apply accumulation.advance (g := delta 6 101000000000 (522/10^48) (767/10^25) 1
    (U i) (V i)) hi
  · exact le_rfl
  intro s hs
  apply delta_scale _ _ _ _ _ _ _ _ hs
  all_goals norm_num [U,V,R]
  all_goals positivity

end SJSULong.TenBillion.Pieces
end
