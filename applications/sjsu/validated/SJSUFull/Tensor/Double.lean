/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Local
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Pass from component bounds to the full equation in chart coordinates.
The two inputs of a quadratic map use the same twelve coordinates.
The proof also works for nonsymmetric coefficient tables.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
open SJSUAnalysis SJSUPacked
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def both (z : Idx → Idx → E) (x y : Phase) :=
  combine (fun i ↦ combine (z i) y) x

theorem both_bound {z : Idx → Idx → E} {r : ℝ} (hz : ∀ i j, ‖z i j‖ ≤ r) (x y : Phase) :
    ‖both z x y‖ ≤ 144*r*‖x‖*‖y‖ := by
  refine (combined_bound (z := fun i ↦ combine (z i) y) (fun i ↦ combined_bound (hz i) y)
    x).trans_eq ?_
  ring

@[expose] def form (z : Idx → Idx → Phase) : Quad Phase :=
  columnsMap (fun i ↦ columnsMap (z i))

theorem form_apply (z : Idx → Idx → Phase) (x y : Phase) :
    form z x y = both z x y := by
  simp only [form,both,columns_apply,combine,sum_apply,
    smul_apply]

theorem both_sub (z z' : Idx → Idx → E) (x y : Phase) :
    both z x y - both z' x y = both (fun i j ↦ z i j-z' i j) x y := by
  simp only [both,combined_sub]

theorem both_fst (z : Idx → Idx → Phase) (x y : Phase) :
    (both z x y).1 = both (fun i j ↦ (z i j).1) x y := by
  simp only [both,combine_fst]

theorem both_snd (z : Idx → Idx → Phase) (x y : Phase) :
    (both z x y).2 = both (fun i j ↦ (z i j).2) x y := by
  simp only [both,combine_snd]

theorem identities (A : Positions →L[ℝ] Positions) (K : Quad Positions)
    (u : Idx → Positions) (v a : Idx → Idx → Positions) (w : Phase) :
    A (both v w w) + K (combine u w) (combine u w) - both a w w =
      both (fun i j ↦ A (v i j) + K (u i) (u j) - a i j) w w := by
  have expand : K (combine u w) (combine u w) =
      ∑ i, pick w i • ∑ j, pick w j • K (u i) (u j) := by
    unfold combine
    rw [map_sum K,sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_apply,map_sum]
    simp only [map_smul]
  rw [expand]
  simp only [both,combine,map_sum,map_smul,smul_sub,smul_add,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

@[expose] def poly (z : Mixed) (t : ℝ) : Quad Phase :=
  form fun i j ↦ arc (z i j) 96 t

@[expose] def accel (z : Mixed) (t : ℝ) (w : Phase) :=
  both (fun i j ↦ atTime (speed (speed (z i j))) 96 t) w w

theorem derivative (z : Mixed) (t : ℝ) (w : Phase) :
    HasDerivWithinAt (fun s ↦ poly z s w w)
      ((poly z t w w).2,accel z t w) window t := by
  let f (i j : Idx) :=
    ((arc (z i j) 96 t).2,atTime (speed (speed (z i j))) 96 t)
  have he : both f w w = ((poly z t w w).2,accel z t w) := by
    apply Prod.ext
    · simp only [poly,form_apply,both_fst,both_snd,f]
    · simp only [both_snd,accel,f]
  rw [← he]
  simp only [poly,form_apply]
  apply HasDerivAt.hasDerivWithinAt
  have row (i : Idx) :
      HasDerivAt (fun s ↦ combine (fun j ↦ arc (z i j) 96 s) w) (combine (f i) w) t :=
    HasDerivAt.fun_sum fun j _ ↦ (arc_deriv (z i j) 96 t).const_smul (pick w j)
  unfold both
  exact HasDerivAt.fun_sum fun i _ ↦ (row i).const_smul (pick w i)

open SJSUAnalysis.PlanarModel
theorem defect {d : SJSUReplay.Jet} {h : Factors} {z : Mixed} {t : ℝ}
    (p : Giga.Probes SJSUReplay.solar massesI d.x d.y d.family d.squares)
    (test : valid d h z = true) (ht : t ∈ window) (w : Phase) :
    let j := path d.data
    ‖tangent (l^2) c (j.center t).1 (poly z t w w).1 +
      curvature (l^2) c (j.center t).1 (j.frame t w).1 (j.frame t w).1 -
        accel z t w‖ ≤ 1/10^10*‖w‖^2 := by
  simp only [path,stepPath,poly,form_apply,both_fst,columns_apply,combine_fst,accel]
  rw [identities]
  exact (both_bound (single_column p test ht) w w).trans (by
    rw [sq, mul_assoc (144 * _)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_self_nonneg _))

end SJSUQuadratic.Tensor
end
