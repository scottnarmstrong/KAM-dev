/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Directions.Region
public import SJSUFull.Directions.Determinant
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Identify the matrix used in the determinant calculation with the physical
linear map. In these coordinates the comparison cube has radius 10⁻²¹.
-/

public section
noncomputable section
namespace SJSUDirections
open SJSUPacked

@[expose] def order : Idx ≃ Axis where
  toFun i := ⟨SJSUReplay.Wire.ix i,by unfold SJSUReplay.Wire.ix; omega⟩
  invFun i := (⟨i.val/6,by omega⟩,⟨(i.val%6)/2,by omega⟩,⟨i.val%2,by omega⟩)
  left_inv := by
    rintro ⟨a,b,c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  right_inv := by
    intro i
    apply Fin.ext
    dsimp [SJSUReplay.Wire.ix]
    omega

@[expose] def vec (x : Axis → ℝ) : Phase :=
  (fun i a => x (order (0,i,a)),fun i a => x (order (1,i,a)))

theorem pick_vec (x : Axis → ℝ) (i : Idx) : pick (vec x) i = x (order i) := by
  obtain ⟨a,b,c⟩ := i
  fin_cases a <;> rfl

@[expose] def coordinates : Phase ≃ₗ[ℝ] (Axis → ℝ) where
  toFun u i := pick u (order.symm i)
  invFun := vec
  left_inv := by
    intro u
    ext i a <;> simp only [vec,Equiv.symm_apply_apply] <;> rfl
  right_inv := by
    intro x
    funext i
    change pick (vec x) (order.symm i) = _
    rw [pick_vec,Equiv.apply_symm_apply]
  map_add' u v := funext fun _ => pick_add u v _
  map_smul' r u := funext fun _ => pick_smul r u _

theorem coordinate (u : Phase) (i : Idx) : coordinates u (order i) = pick u i := by
  change pick u (order.symm (order i)) = _
  rw [Equiv.symm_apply_apply]

@[expose] def scale : Phase →ₗ[ℝ] Phase := (10^21:ℝ) • shift.toLinearMap

@[expose] def normalized : Matrix Axis Axis ℝ :=
  (10^21 / 2^100:ℝ) • displacement.map fun n => (n:ℝ)

theorem entry_eq (v : Array Int) (i j : Idx) :
    square v (order i) (order j) = SJSUTaylor.matrix v i j := rfl

theorem normalized_entry (i j : Idx) :
    normalized (order i) (order j) =
    (10^21 / 2^100:ℝ) * (SJSUTaylor.matrix coefficients i j:ℝ) := by
  rw [normalized,Matrix.smul_apply,Matrix.map_apply,displacement,entry_eq]
  rfl

theorem conversion :
    (coordinates : Phase →ₗ[ℝ] (Axis → ℝ)) ∘ₗ scale ∘ₗ
      (coordinates.symm : (Axis → ℝ) →ₗ[ℝ] Phase) = Matrix.toLin' normalized := by
  apply LinearMap.ext
  intro x
  funext i
  obtain ⟨u,rfl⟩ := coordinates.surjective x
  obtain ⟨k,rfl⟩ := order.surjective i
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    coordinate,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
  change pick ((10^21:ℝ) • (readMap (SJSUTaylor.matrix coefficients) 100 u)) k = _
  rw [pick_smul,read_row,Finset.mul_sum,← order.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [coordinate,normalized_entry]
  ring

theorem scale_det : LinearMap.det scale = (10^21 / 2^100:ℝ)^12 * (signedDet:ℝ) := by
  rw [← LinearMap.det_conj scale coordinates,conversion,LinearMap.det_toLin',
    normalized,Matrix.det_smul,← Int.cast_det,determinant]
  rw [show Fintype.card Axis = 12 from Fintype.card_fin 12]

end SJSUDirections
end
