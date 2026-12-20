/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Models
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Initial data in project coordinates. The maximum norms use the
individual Cartesian components, including the body blocks. -/
public section
noncomputable section
namespace SJSUAnalysis
open Canonical
variable {d : ℕ} {l μ : ℝ} {ν c : Fin 3 → ℝ}

theorem closeState {x y : State d} {r : ℝ} (hr : 0 ≤ r)
    (hq : ∀ i k, |x.1 i k-y.1 i k| ≤ r) (hv : ∀ i k, |x.2 i k-y.2 i k| ≤ r) :
    ‖x-y‖ ≤ r := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro k
    rw [Real.norm_eq_abs]
    exact hq i k
  · apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro k
    rw [Real.norm_eq_abs]
    exact hv i k

@[expose] def fromPhysical (l : ℝ) (ν c : Fin 3 → ℝ) (x : State d) :=
  pack (toCanonical l ν c x)

theorem physical_inverse (h : Scaling l μ ν c) (x : State d) :
    input l μ ν (fromPhysical l ν c x) = x := by
  rw [fromPhysical,input,unpack_pack]
  refine Prod.ext rfl ?_
  funext i
  change l • speed μ ν (momentum l ν c x.2) i = x.2 i
  rw [h.speed_eq,smul_smul,mul_one_div_cancel h.time.ne',one_smul]

theorem blocks_close {x y : Flat d} {r : ℝ} (u : ‖x-y‖ ≤ r) (i : Fin 3) :
    ‖blocks x i-blocks y i‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans u)).mpr
  intro k
  exact (norm_le_pi_norm (x-y) (finProdFinEquiv (i,k))).trans u

theorem input_close (h : Scaling l μ ν c) (hl : l ≤ 63/10)
    (hc : μ ≤ 1/1000) (hn : ∀ i, 1/ν i ≤ 22)
    {x y : Phase d} {r : ℝ} (u : ‖x-y‖ ≤ r) :
    ‖input l μ ν x-input l μ ν y‖ ≤ 139*r := by
  have hr := (norm_nonneg _).trans u
  rw [Prod.norm_def] at u
  have hq : ‖x.1-y.1‖ ≤ r := le_trans (le_max_left _ _) u
  have hp : ‖x.2-y.2‖ ≤ r := le_trans (le_max_right _ _) u
  have ht : 0 ≤ 139*r := mul_nonneg (by norm_num) hr
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg ht).mpr
    exact fun i ↦ (blocks_close hq i).trans (by linarith)
  apply (pi_norm_le_iff_of_nonneg ht).mpr
  intro i
  change ‖l • speed μ ν (blocks x.2) i-l • speed μ ν (blocks y.2) i‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg h.time.le]
  have hs : ‖speed μ ν (blocks x.2) i-speed μ ν (blocks y.2) i‖ ≤
      22*r + (1/1000)*(3*r) := by
    rw [speed,speed,add_sub_add_comm,← smul_sub,← smul_sub,← Finset.sum_sub_distrib]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_smul,Real.norm_of_nonneg (one_div_pos.mpr (h.positive i)).le]
      exact mul_le_mul (hn i) (blocks_close hp i) (norm_nonneg _) (by norm_num)
    rw [norm_smul,Real.norm_of_nonneg h.small.le]
    apply mul_le_mul hc _ (norm_nonneg _) (by norm_num)
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ blocks_close hp j
  exact (mul_le_mul hl hs (norm_nonneg _) (by norm_num)).trans (by linarith)

namespace PlanarModel
theorem lipschitz {x y : Phase d} {r : ℝ} (u : ‖x-y‖ ≤ r) :
    ‖input PlanarModel.l PlanarModel.μ PlanarModel.ν x -
      input PlanarModel.l PlanarModel.μ PlanarModel.ν y‖ ≤ 139*r := by
  apply input_close PlanarModel.scaling PlanarModel.l_bounds.2 _ _ u
  · norm_num [PlanarModel.μ,PlanarModel.c,Orbital.three]
  · intro i
    fin_cases i <;> norm_num [PlanarModel.ν,PlanarModel.μ,PlanarModel.c,Orbital.three]

end PlanarModel
end SJSUAnalysis
end
