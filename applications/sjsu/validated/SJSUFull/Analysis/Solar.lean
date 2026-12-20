/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
Shared preliminary regions and rounded-up force bounds for both sets of masses.
The final bands depend on the observations of each experiment.
-/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set

@[expose] def three {T : Type} (j s u : T) (i : Fin 3) : T :=
  if i = 0 then j else if i = 1 then s else u

@[expose] def shell : Fin 3 → Band :=
  three ⟨51/10,53/10,0,7/100⟩ ⟨93/10,98/10,0,1/10⟩ ⟨185/10,20,0,8/100⟩

@[expose] def speedCap : Fin 3 → ℝ := three (31/10) (24/10) (17/10)
@[expose] def massCap : Fin 3 → ℝ := three (96/100000) (29/100000) (44/1000000)
@[expose] def forceCap : Fin 3 → ℝ := three (18/10000) (71/10000) (25/10000)

@[expose] def margins (node goal : Fin 3 → Band) (i : Fin 3) : Margins :=
  ⟨shell i,node i,goal i,speedCap i,forceCap i⟩

variable {κ : ℝ} {c : Fin 3 → ℝ}

structure SolarData (κ : ℝ) (c : Fin 3 → ℝ) : Prop where
  gravity : κ ∈ Icc (39:ℝ) (399/10)
  masses : ∀ i, c i ∈ Icc (0:ℝ) (massCap i)

theorem mass_max (i : Fin 3) : massCap i ≤ 1/1000 := by
  fin_cases i <;> norm_num [massCap,three]

theorem SolarData.physical (h : SolarData κ c) : Physical κ c := by
  refine ⟨⟨h.gravity.1, h.gravity.2.trans (by norm_num)⟩,fun i ↦ (h.masses i).1,?_⟩
  intro i
  have hk : 0 ≤ κ := by linarith only [h.gravity.1]
  have hs := (h.masses i).2.trans (mass_max i)
  constructor
  · exact h.gravity.1.trans (le_mul_of_one_le_right hk
      (le_add_of_nonneg_right (h.masses i).1))
  · exact le_trans (mul_le_mul h.gravity.2 (add_le_add (le_refl _) hs)
      (add_nonneg zero_le_one (h.masses i).1) (by norm_num)) (by norm_num)

theorem shell_apart (i k : Fin 3) (hne : i ≠ k) : 0 < separation shell i k := by
  fin_cases i <;> fin_cases k <;> try exact (hne rfl).elim
  all_goals
    norm_num [separation,shell,three,Band.peri,Band.apo,max_def]

theorem upper_force (i : Fin 3) : totalPerturbation massCap shell i ≤ forceCap i := by
  have e0 : Finset.univ.erase (0 : Fin 3) = {1,2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0,2} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0,1} := by decide
  fin_cases i <;>
    norm_num [totalPerturbation,e0,e1,e2,separation,shell,Band.peri,Band.apo,three,
      max_def,massCap,forceCap]

theorem SolarData.sufficient {node goal : Fin 3 → Band} (h : SolarData κ c)
    (ht : ∀ i, Adequate (margins node goal i)) : Sufficient c (margins node goal) := by
  refine ⟨ht,shell_apart,?_⟩
  intro i
  apply le_trans _ (upper_force i)
  unfold totalPerturbation
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (h.masses k).2 (by positivity)

end SJSUAnalysis.Orbital
end
