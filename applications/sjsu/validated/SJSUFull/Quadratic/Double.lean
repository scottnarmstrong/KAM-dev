/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Column
import Mathlib.Tactic.Ring

/-!
Applying the table of ordered pairs to two arguments. This also handles
data stored in the upper triangle and reflected to the lower one.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def collect (a : ChartEntry E) (u v : Phase) : E :=
  combine (fun i ↦ combine (a i) v) u

@[expose] def lift (a : ChartEntry Phase) : Quad Phase :=
  columnsMap fun i ↦ columnsMap (a i)

theorem lift_apply (a : ChartEntry Phase) (u v : Phase) :
    lift a u v = collect a u v := by
  simp only [lift,collect,columns_apply,combine,sum_apply,
    smul_apply]

theorem collect_fst (a : ChartEntry Phase) (u v : Phase) :
    (collect a u v).1 = collect (fun i j ↦ (a i j).1) u v := by
  simp only [collect,combine_fst]

theorem collect_snd (a : ChartEntry Phase) (u v : Phase) :
    (collect a u v).2 = collect (fun i j ↦ (a i j).2) u v := by
  simp only [collect,combine_snd]

theorem collect_sub (a b : ChartEntry E) (u v : Phase) :
    collect a u v - collect b u v = collect (fun i j ↦ a i j-b i j) u v := by
  simp only [collect,combined_sub]

theorem collect_add (a b : ChartEntry E) (u v : Phase) :
    collect a u v + collect b u v = collect (fun i j ↦ a i j+b i j) u v := by
  simp only [collect,combine,smul_add,Finset.sum_add_distrib]

theorem collect_le {a : ChartEntry E} {r : ℝ} (h : ∀ i j, ‖a i j‖ ≤ r) (u : Phase) :
    ‖collect a u u‖ ≤ 144*r*‖u‖^2 := by
  apply (combined_bound (z := fun i ↦ combine (a i) u)
    (fun i ↦ combined_bound (h i) u) u).trans
  push_cast
  exact le_of_eq (by ring)

theorem collect_linear (A : Plane →L[ℝ] Plane) (a : ChartEntry Plane) (u v : Phase) :
    A (collect a u v) = collect (fun i j ↦ A (a i j)) u v := by
  simp only [collect,combine,map_sum,map_smul]

theorem collect_bilinear (A : Quad Plane) (a b : Index → Plane) (u v : Phase) :
    A (combine a u) (combine b v) = collect (fun i j ↦ A (a i) (b j)) u v := by
  simp only [collect,combine,map_sum,map_smul,sum_apply,
    smul_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

end SJSUQuadratic.Finite
end
