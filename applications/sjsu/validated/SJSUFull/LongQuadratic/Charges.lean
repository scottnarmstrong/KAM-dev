/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.LongQuadratic.Plan
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Charge the actual join tolerance at each index. A successful scalar test
gives every step the allowance required to enter the next quadratic chart.
-/

public section
noncomputable section
namespace SJSUQuadratic.Long.Design
open SJSUAnalysis SJSUReplay Finset

variable (d : Design)

theorem splitCharge (i : ℕ) :
    d.charge i = d.ordinary + fee i (d.restart-d.ordinary) := by
  unfold charge Giga.U Giga.V fee
  split
  · rw [add_sub_cancel]
    rfl
  · rw [add_zero,add_zero,add_zero]
    rfl

theorem atZero : d.radius 0 = d.r := by simp [radius]

theorem next (i : ℕ) : d.radius (i+1) = d.radius i + d.charge i := by
  rw [radius,radius,sum_range_succ,add_assoc]

theorem exactSum : ∑ i ∈ range d.plan.ticks, d.charge i = d.total := by
  simp only [splitCharge,sum_add_distrib,fee_total,sum_const,card_range,nsmul_eq_mul,total]

variable {d : Design} (g : d.Fits)
include g

theorem Fits.nonnegative (i : ℕ) : 0 ≤ d.charge i := by
  have hr := g.positive.trans g.ordered
  have hb := g.frame
  have hh := g.bend
  have hw := g.join
  have hl := g.defect
  have hu : 0 ≤ Giga.U i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
  have hv : 0 ≤ Giga.V i := add_nonneg (by norm_num) (fee_nonneg i (by norm_num))
  apply div_nonneg (mul_nonneg g.bound _) (sub_nonneg.mpr g.contraction.le)
  unfold mismatch Trial.cost Trial.size Trial.curve Trial.slope ε D
  positivity

theorem Fits.rangeAt {i : ℕ} (hi : i ≤ d.plan.ticks) :
    0 ≤ d.radius i ∧ d.radius i ≤ d.R := by
  have hu : ∑ j ∈ range i, d.charge j ≤ d.R-d.r := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun j _ _ ↦ g.nonnegative j)) ?_
    rw [d.exactSum]
    exact g.sum
  exact ⟨add_nonneg g.positive (sum_nonneg (fun j _ ↦ g.nonnegative j)),
    le_sub_iff_add_le'.mp hu⟩

theorem Fits.vertex {i : ℕ} (hi : i ≤ d.plan.ticks) :
    d.B*d.radius i + d.H*(d.radius i)^2 ≤ 1/10^7 := by
  obtain ⟨hr,hs⟩ := g.rangeAt hi
  exact (add_le_add (mul_le_mul_of_nonneg_left hs g.frame)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hs _) g.bend)).trans g.small

theorem Fits.allowance {i : ℕ} (hi : i < d.plan.ticks) :
    Allowance ε D d.L d.B d.H d.C d.H (Giga.U i) (Giga.V i) d.W
      (d.radius i) (d.radius (i+1)) d.R := by
  refine ⟨(g.vertex hi.le).trans (by norm_num),?_,(g.rangeAt hi).2,g.size,g.contraction,?_⟩
  · rw [next]
    exact le_add_of_nonneg_right (g.nonnegative i)
  rw [next,add_sub_cancel_left,charge,price]
  change _ ≤ (1-d.rate) * (_ / (1-d.rate))
  rw [mul_div_cancel₀ _ (sub_pos.mpr g.contraction).ne']

end SJSUQuadratic.Long.Design
end
