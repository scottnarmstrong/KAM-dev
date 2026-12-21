/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Giga.Plans
public import SJSUFull.Giga.Tolerance
public import SJSUFull.Replay.Charges
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Test the sum of all charges at the initial frame radius. Only the last
step of a 2,500-year block can require a larger endpoint allowance.
The scalar test is independent of the trajectory and the chosen basis.
-/

public section
noncomputable section
namespace SJSUReplay.Giga
open SJSUAnalysis Finset

@[expose] def Plan.ticks (p : Plan) : Nat := 10000*p.blocks
@[expose] def U (i : Nat) := (2*(1/2^160) : ℝ) + fee i (1/2^130)
@[expose] def V (i : Nat) := (24/2^96 : ℝ) + fee i (12/2^62)

variable (C r : ℝ)

@[expose] def price (u v : ℝ) := delta 6 C (3/10^42) (8/10^22) 1 u v r
@[expose] def ordinary := price C r (2*(1/2^160)) (24/2^96)
@[expose] def restart := price C r (2*(1/2^160)+1/2^130) (24/2^96+12/2^62)
@[expose] def cost (i : Nat) := price C r (U i) (V i)
@[expose] def radius (i : Nat) := majorant (cost C r) r i

/-- The arithmetic plan, inverse bound, frame radius and physical radius. -/
structure Fits (p : Plan) (C r ρ : ℝ) : Prop where
  inverse : InvertibleTest p.peak (1/2^12) (18/2^60) C
  bound : 0 ≤ C
  positive : 0 < r
  small : 6*(10*r) ≤ 1/10^12
  input : 0 ≤ ρ
  initial : C*(ρ+1/2^160) ≤ r
  total : p.ticks*ordinary C r + (↑(p.ticks/10000 : Nat) : ℝ)*(restart C r-ordinary C r) ≤ 9/10*r

theorem splitCost (i : Nat) :
    cost C r i = ordinary C r + fee i (restart C r-ordinary C r) := by
  unfold cost U V fee
  split
  · rw [add_sub_cancel]
    rfl
  · rw [add_zero,add_zero,add_zero]
    rfl

variable {p : Plan} {C r ρ : ℝ} (h : Fits p C r ρ)
include h

theorem Fits.accumulation : Accumulation (cost C r) p.ticks r := by
  refine ⟨h.positive,?_,?_⟩
  · intro i _
    have hu : 0 ≤ U i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
    have hv : 0 ≤ V i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
    have hc := h.bound
    have hr := h.positive
    unfold cost price delta forcing
    positivity
  simp only [splitCost,sum_add_distrib,fee_total,sum_const,card_range,nsmul_eq_mul]
  exact h.total

theorem Fits.close {i : Nat} (hi : i ≤ p.ticks) : 6*radius C r i ≤ 1/10^12 :=
  (mul_le_mul_of_nonneg_left (h.accumulation.cap hi) (by norm_num : (0:ℝ) ≤ 6)).trans h.small

theorem Fits.advance {i : Nat} (hi : i < p.ticks) :
    radius C r i + delta 6 C (3/10^42) (8/10^22) 1 (U i) (V i) (radius C r i) ≤
      radius C r (i+1) := by
  unfold radius
  apply h.accumulation.advance (g := delta 6 C (3/10^42) (8/10^22) 1 (U i) (V i)) hi
  · exact le_rfl
  intro s hs
  have hu : 0 ≤ U i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
  have hv : 0 ≤ V i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
  apply delta_scale _ h.bound _ _ _ hu hv h.positive.le hs
  all_goals norm_num

end SJSUReplay.Giga
end
