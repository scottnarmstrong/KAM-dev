/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.ColumnProbe
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Phase components in the order position, velocity, then body and coordinate. -/
public section
noncomputable section
namespace SJSUPacked
open SJSUAnalysis

abbrev Idx := Fin 2 × Fin 3 × Fin 2
abbrev Phase := State 2
abbrev Positions := Configuration 2
abbrev Table := Idx → Track

@[expose] def pick (w : Phase) (i : Idx) : ℝ :=
  if i.1 = 0 then w.1 i.2.1 i.2.2 else w.2 i.2.1 i.2.2

theorem pick_add (w v : Phase) (i : Idx) : pick (w+v) i = pick w i + pick v i := by
  unfold pick
  split <;> rfl
theorem pick_sub (w v : Phase) (i : Idx) : pick (w-v) i = pick w i - pick v i := by
  unfold pick
  split <;> rfl
theorem pick_smul (r : ℝ) (w : Phase) (i : Idx) : pick (r • w) i = r * pick w i := by
  unfold pick
  split <;> rfl

theorem pick_bound (w : Phase) (i : Idx) : |pick w i| ≤ ‖w‖ := by
  unfold pick
  rw [← Real.norm_eq_abs]
  split
  · exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (fstNorm _))
  exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (sndNorm _))

theorem phase_bound {w : Phase} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |pick w i| ≤ r) : ‖w‖ ≤ r := by
  rw [Prod.norm_def]
  exact max_le (config_bound hr fun i k ↦ h (0,i,k)) (config_bound hr fun i k ↦ h (1,i,k))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def combine (z : Idx → E) (w : Phase) : E := ∑ i, pick w i • z i

@[expose] def columnsMap (z : Idx → E) : Phase →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := combine z
    map_add' := by
      intro w v
      simp only [combine,pick_add,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro r w
      simp only [RingHom.id_apply,combine,pick_smul,Finset.smul_sum,smul_smul] }

theorem columns_apply (z : Idx → E) (w : Phase) : columnsMap z w = combine z w := rfl

theorem combined_bound {z : Idx → E} {r : ℝ} (hh : ∀ i, ‖z i‖ ≤ r) (w : Phase) :
    ‖combine z w‖ ≤ 12*r*‖w‖ := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i : Idx, ‖w‖*r)
  · apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (pick_bound _ _) (hh _) (norm_nonneg _) (norm_nonneg _)
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Idx = 12 by decide,nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

theorem combined_sub (z z' : Idx → E) (w : Phase) :
    combine z w - combine z' w = combine (fun i ↦ z i-z' i) w := by
  simp only [combine,smul_sub,Finset.sum_sub_distrib]

theorem combine_fst (z : Idx → Phase) (w : Phase) :
    (combine z w).1 = combine (fun i ↦ (z i).1) w := by
  simp only [combine,Prod.fst_sum,Prod.smul_fst]

theorem combine_snd (z : Idx → Phase) (w : Phase) :
    (combine z w).2 = combine (fun i ↦ (z i).2) w := by
  simp only [combine,Prod.snd_sum,Prod.smul_snd]

@[expose] def stepPath (x : Track) (y : Table) : PathData 2 where
  center := arc x 160
  accel := atTime (speed (speed x)) 160
  frame t := columnsMap fun i ↦ arc (y i) 96 t
  frameAccel t w := combine (fun i ↦ atTime (speed (speed (y i))) 96 t) w

theorem step_deriv (x : Track) (y : Table) (t : ℝ) (w : Phase) :
    HasDerivAt (fun s ↦ (stepPath x y).frame s w)
      (((stepPath x y).frame t w).2,(stepPath x y).frameAccel t w) t := by
  have hh : HasDerivAt (fun s ↦ combine (fun i ↦ arc (y i) 96 s) w)
      (combine (fun i ↦ ((arc (y i) 96 t).2,atTime (speed (speed (y i))) 96 t)) w) t :=
    HasDerivAt.fun_sum fun i _ ↦ (arc_deriv (y i) 96 t).const_smul (pick w i)
  apply (show combine (fun i ↦ ((arc (y i) 96 t).2,atTime (speed (speed (y i))) 96 t)) w =
      (((stepPath x y).frame t w).2,(stepPath x y).frameAccel t w) from ?_) ▸ hh
  apply Prod.ext
  · rw [combine_fst]
    exact (combine_snd (fun i ↦ arc (y i) 96 t) w).symm
  exact combine_snd _ _

end SJSUPacked
end
