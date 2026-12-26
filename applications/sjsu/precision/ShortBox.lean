/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Input
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Physical initial conditions for the thousand-year canonical box

The conversion includes the common change of the Sun's velocity.
It proves a set inclusion at the epoch only.
-/
public section
noncomputable section
namespace SJSUAnalysis.PlanarModel
open Canonical Orbital

variable {d : ℕ}

private theorem sun_change {v w : Configuration d} {s : ℝ} (h : ‖v-w‖ ≤ s) :
    ‖reflex c v - reflex c w‖ ≤ 1/500*s := by
  have hs := (norm_nonneg _).trans h
  have mass : ∀ i, 0 ≤ c i := by
    intro i
    fin_cases i <;> norm_num [c,three]
  have total : ∑ i, c i ≤ 1/500 := by
    norm_num [Fin.sum_univ_succ,c,three]
  have pos : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ ↦ mass i
  have scale : 0 ≤ 1/(1+∑ i, c i) := (one_div_pos.mpr scaling.total).le
  have small : 1/(1+∑ i, c i) ≤ 1 := by
    rw [div_le_iff₀ scaling.total]
    linarith
  rw [reflex,reflex,← smul_sub,norm_smul,Real.norm_of_nonneg scale]
  refine (mul_le_of_le_one_left (norm_nonneg _) small).trans ?_
  rw [weighted,weighted,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right total hs)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (mass i)]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (v-w) i).trans h) (mass i)

theorem canonical_bound {x y : State d} {r s : ℝ}
    (hq : ‖x.1-y.1‖ ≤ r) (hv : ‖x.2-y.2‖ ≤ s)
    (budget : (100/628)*(s+1/500*s) ≤ r) :
    ‖fromPhysical l ν c x - fromPhysical l ν c y‖ ≤ r := by
  have hr := (norm_nonneg _).trans hq
  have hs := (norm_nonneg _).trans hv
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro k
    let i := (finProdFinEquiv.symm k).1
    let j := (finProdFinEquiv.symm k).2
    exact (norm_le_pi_norm ((x.1-y.1) i) j).trans ((norm_le_pi_norm (x.1-y.1) i).trans hq)
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro k
  let i := (finProdFinEquiv.symm k).1
  let j := (finProdFinEquiv.symm k).2
  refine (norm_le_pi_norm (momentum l ν c x.2 i - momentum l ν c y.2 i) j).trans ?_
  have hν : ∀ a, ν a ≤ 1 := by
    intro a
    fin_cases a <;> norm_num [ν,μ,c,three]
  have hz : ν i / l ≤ 100/628 := by
    rw [div_le_iff₀ scaling.time]
    linarith only [hν i,l_bounds.1]
  rw [momentum,momentum,← smul_sub,sub_sub_sub_comm,norm_smul,
    Real.norm_of_nonneg (div_nonneg (scaling.positive i).le scaling.time.le)]
  refine le_trans ?_ budget
  apply mul_le_mul hz _ (norm_nonneg _) (by norm_num)
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_le_pi_norm (x.2-y.2) i).trans hv) (sun_change hv))

/-- Each position may vary by 14,959.78707 m, each velocity by 2.97 mm/s.
The dimensions are independent and may change simultaneously. -/
theorem short_box {x y : State 2}
    (hq : ‖x.1-y.1‖ ≤ (1495978707/100000)/149597870700)
    (hv : ‖x.2-y.2‖ ≤ (297/100000)*31557600/149597870700) :
    ‖fromPhysical l ν c x - fromPhysical l ν c y‖ ≤ 1/10^7 :=
  canonical_bound (hq.trans (by norm_num)) hv (by norm_num)

#print axioms short_box

end SJSUAnalysis.PlanarModel
end
end
