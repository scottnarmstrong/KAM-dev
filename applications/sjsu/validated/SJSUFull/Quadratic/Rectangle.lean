/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Witness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Project a componentwise input rectangle through the proposed basis.
A rational inverse suffices. The common center displacement is summed
with its signs before the magnitudes of the uncertain terms are added.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational

structure Rectangle where
  center : Point 2
  width : Point 2

namespace Rectangle

@[expose] def contains (d : Rectangle) (x : Phase) :=
  ∀ i, |pick (x-readPoint d.center) i| ≤ (d.width i:ℝ)

@[expose] def reverse (d : Rectangle) : Rectangle :=
  ⟨reversePoint d.center,d.width⟩

theorem flip {d : Rectangle} {x : Phase} (h : d.contains x) :
    d.reverse.contains (SJSUAnalysis.flip x) := by
  intro i
  have he := h i
  rw [reverse,reverse_read]
  obtain ⟨b,i,j⟩ := i
  fin_cases b
  · exact he
  change |-x.2 i j - -(readPoint d.center).2 i j| ≤ (d.width (1,i,j):ℝ)
  rw [neg_sub_neg,abs_sub_comm]
  exact he

@[expose] def offset (d : Rectangle) (y : Point 2) (P : Square 2) (i : Index) :=
  ∑ j, (d.center j - y j)*P i j

@[expose] def bound (d : Rectangle) (y : Point 2) (P : Square 2) (i : Index) :=
  |d.offset y P i| + ∑ j, d.width j * |P i j|

theorem estimate {d : Rectangle} {x : Phase} (h : d.contains x)
    (y : Point 2) (P : Square 2) (i : Index) :
    |pick (readMap P (x-readPoint y)) i| ≤ (d.bound y P i:ℝ) := by
  rw [show x-readPoint y = readPoint d.center-readPoint y+(x-readPoint d.center)
    from (sub_add_sub_cancel' _ _ _).symm,map_add,pick_add,bound,Rat.cast_add]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · simp only [read_row,pick_sub,read_pick,offset,Rat.cast_abs,Rat.cast_sum,
      Rat.cast_mul,Rat.cast_sub,le_refl]
  rw [read_row,Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [Rat.cast_mul,Rat.cast_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)

theorem identity {F P : Square 2} (h : matrixMul F P = eye 2) (x : Phase) :
    readMap F (readMap P x) = x := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply phase_bound le_rfl
  intro i
  rw [pick_sub,← read_product,h,read_identity,sub_self,abs_zero]

structure Entry (d : Rectangle) (a : Witness) (P : Square 2) (s : ℚ) : Prop where
  tests : a.Tests
  inverse : matrixMul (a.node 0).point.F P = eye 2
  rows : ∀ i, d.bound (a.node 0).point.z P i ≤ s
  nonnegative : 0 ≤ s
  radius : 0 ≤ a.r 0
  factor : Scalar.rate (a.node 0) (a.r 0) < 1
  bound : s+(a.node 0).C*((a.node 0).H*(a.r 0)^2) ≤ a.r 0

theorem Entry.start {d : Rectangle} {a : Witness} {P : Square 2} {s : ℚ}
    (h : d.Entry a P s) {x : Phase} (hx : d.contains x) : a.trace.Starts x s := by
  refine ⟨Rat.cast_nonneg.mpr h.radius,?_,?_,?_⟩
  · refine ⟨readMap P (x-readPoint (a.node 0).point.z),?_,(identity h.inverse _).symm⟩
    exact phase_bound (Rat.cast_nonneg.mpr h.nonnegative) fun i ↦
      (estimate hx _ _ _).trans (Rat.cast_le.mpr (h.rows i))
  · have hh := (Rat.cast_lt (K := ℝ)).mpr h.factor
    rw [Scalar.cast_rate,Rat.cast_one] at hh
    exact hh
  have hh := (Rat.cast_le (K := ℝ)).mpr h.bound
  push_cast at hh
  exact hh

end Rectangle
end SJSUQuadratic.Finite
end
