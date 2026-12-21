/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Double
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The stored quadratic coefficient has a bound for every output
coordinate. Both copies of an off-diagonal entry count in the sum.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational

structure Node where
  point : Corner 2
  second : ChartEntry (Point 2)
  H : ℚ

namespace Node
variable {a : Node}

@[expose] def B (a : Node) := (a.point.b : ℚ)/2^104
@[expose] def C (a : Node) := 1001/1000*((a.point.p : ℚ)/2^32)

@[expose] def chart (a : Node) : Chart Plane :=
  ⟨readCorner a.point,lift (fun i j ↦ readPoint (a.second i j))⟩

@[expose] def row (a : Node) (k : Index) := ∑ i, ∑ j, |a.second i j k|

structure Test (a : Node) : Prop where
  frame : FrameCheck a.point
  cap : a.point.p ≤ 11000000*2^32
  nonneg : 0 ≤ a.H
  check : ∀ k, a.row k ≤ a.H

theorem estimate (a : Node) (u v : Phase) (k : Index) :
    |pick (a.chart.bend u v) k| ≤ (a.row k : ℝ)*‖u‖*‖v‖ := by
  simp only [chart,lift_apply,collect,pick_combine,read_pick,row,Rat.cast_sum,
    Rat.cast_abs,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  apply (mul_le_mul (pick_bound u i) (Finset.abs_sum_le_sum_abs _ _)
    (abs_nonneg _) (norm_nonneg _)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,mul_comm |pick v j|,← mul_assoc,mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_left (pick_bound v j)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))

theorem Test.bend (h : a.Test) : Bounded a.chart.bend (a.H:ℝ) := by
  have hn := (Rat.cast_nonneg (K := ℝ)).mpr h.nonneg
  refine ⟨hn,?_⟩
  intro u v
  apply phase_bound (by positivity)
  intro k
  exact (a.estimate u v k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (h.check k)) (norm_nonneg u)) (norm_nonneg v))

theorem Test.sound (h : a.Test) : a.chart.Good a.B a.C a.H := by
  refine ⟨?_,h.bend⟩
  have hp : (a.point.p:ℝ)/2^32 ≤ 11000000000 := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast h.cap.trans (by decide : 11000000*2^32 ≤ 11000000000*2^32)
  unfold B C
  push_cast
  exact h.frame.rounded.controlled (weightedTest (by positivity) hp)
    (by positivity) (by positivity)

end Node
end SJSUQuadratic.Finite
end
