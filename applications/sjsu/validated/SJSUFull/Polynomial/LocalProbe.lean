/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Columns
public import SJSUFull.Analysis.PathTests
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite collection of integer tests suffices for the real local path tests. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis SJSUAnalysis.Edge

theorem action_add (j : TwoMatrix) (t : ℝ) (u v : Vec 2) :
    action j t (u+v) = action j t u + action j t v := by
  funext i
  simp only [action,Pi.add_apply]
  ring

theorem action_smul (j : TwoMatrix) (t r : ℝ) (u : Vec 2) :
    action j t (r • u) = r • action j t u := by
  funext i
  simp only [action,Pi.smul_apply,smul_eq_mul]
  ring

@[expose] def tilt (p : Family) (m : Masses) (t : ℝ) : Positions →ₗ[ℝ] Positions where
  toFun := fun u ↦ assemble (mass m) (fun i ↦ action (p.sun i).j t (u i))
    (fun i k ↦ action (p.pair i k).j t (u i-u k))
  map_add' := by
    intro u v
    rw [← assemble_add]
    congr 1
    · funext i
      simp only [Pi.add_apply,action_add]
    funext i k
    simp only [Pi.add_apply,add_sub_add_comm,action_add]
  map_smul' := by
    intro r u
    rw [RingHom.id_apply,← assemble_smul]
    congr 1
    · funext i
      simp only [Pi.smul_apply,action_smul]
    funext i k
    simp only [Pi.smul_apply,← smul_sub,action_smul]

theorem tilt_sum (x : Track) (p : Family) (m : Masses) (t : ℝ) (z : Idx → Positions)
    (w : Phase) :
    approximateTangent (family x p) (mass m) t (combine z w) =
    combine (fun i ↦ approximateTangent (family x p) (mass m) t (z i)) w := by
  change tilt p m t (combine z w) = combine (fun i ↦ tilt p m t (z i)) w
  simp only [combine,map_sum,map_smul]

/-- Every field consists only of integer tests on a fixed number of inputs. -/
structure Probes (g : ℤ) (m : Masses) (x : Track) (y : Table) (p : Family) : Prop where
  stateGrid : OnGrid x 74 165
  frameGrid : ∀ i, OnGrid (y i) 44 99
  edges : EdgeProbes x g p
  trajectory : ∀ i a, centerProbe x p m i a = true
  transport : ∀ j i a, columnProbe (y j) p m i a = true

variable {x : Track} {y : Table} {p : Family} {g : ℤ} {κ : ℝ} {m : Masses}

theorem Probes.path (h : Probes g m x y p) (hk : κ ∈ Icc (39:ℝ) 40)
    (hg : |κ - (g:ℝ)/2^160| ≤ 1/2^160) (hm : ∀ i, (m i).natAbs ≤ 2^160) :
    PathTests κ (mass m) planarTolerance (family x p) (stepPath x y) := by
  refine ⟨fun t _ ↦ (arc_deriv x 160 t).hasDerivWithinAt,?_,
    fun t _ w ↦ (step_deriv x y t w).hasDerivWithinAt,h.edges.pass hk hg h.stateGrid rfl,
    fun _ ht ↦ center_pass h.stateGrid h.edges hm h.trajectory rfl rfl ht,?_,?_⟩
  · exact fun t _ ↦ (atTime_deriv (speed (speed x)) 160 t).continuousAt.continuousWithinAt
  · intro t ht w
    change ‖(combine (fun i ↦ arc (y i) 96 t) w).1‖ ≤ _
    rw [combine_fst]
    exact (combined_bound (z := fun i ↦ atTime (y i) 96 t)
      (fun i ↦ position_col (h.frameGrid i) ht) w).trans_eq
      (by norm_num [planarTolerance])
  intro t ht w
  change ‖approximateTangent (family x p) (mass m) t (combine (fun i ↦ arc (y i) 96 t) w).1 -
    combine (fun i ↦ atTime (speed (speed (y i))) 96 t) w‖ ≤ _
  rw [combine_fst,tilt_sum,combined_sub]
  apply (combined_bound (r := 87/2^64) _ w).trans
  · exact mul_le_mul_of_nonneg_right (by norm_num [planarTolerance]) (norm_nonneg w)
  exact fun i ↦ column_pass (h.frameGrid i) h.edges hm (h.transport i) ht

end SJSUPacked
end
