/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Accounting for the error in the dyadic mass ratios used in a polynomial test. -/
public section
noncomputable section
namespace SJSUAnalysis
open Set Edge
variable {d : ℕ} {c m : Fin 3 → ℝ} {μ a b e r : ℝ} {f f' : Configuration d} {g g' : Mutual d}

theorem massChange (hc : ∀ i, |c i - m i| ≤ μ)
    (hf : ∀ i, ‖f i‖ ≤ a) (hg : ∀ i k, i ≠ k → ‖g i k‖ ≤ b) :
    ‖assemble c f g - assemble m f g‖ ≤ 3*(μ*a) + 2*(μ*b) := by
  have ha := (norm_nonneg _).trans (hf 0)
  have hb := (norm_nonneg _).trans (hg 0 1 (by decide))
  have hm := (abs_nonneg _).trans (hc 0)
  have aux {w : Vec d} {u : ℝ} (j : Fin 3) (hw : ‖w‖ ≤ u) :
      ‖(c j - m j) • w‖ ≤ μ*u := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hc j) hw (norm_nonneg _) hm
  have hs : ‖∑ j, (c j - m j) • f j‖ ≤ 3*(μ*a) := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (g := fun _ ↦ μ*a) fun j _ ↦ aux j (hf j)).trans
    simp
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hp : ‖∑ j ∈ Finset.univ.erase i, (c j - m j) • g i j‖ ≤ 2*(μ*b) := by
    apply (norm_sum_le _ _).trans
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ μ*b)
      (fun j hj ↦ aux j (hg i j (Finset.mem_erase.mp hj).1.symm))) ?_
    simp [Finset.card_erase_of_mem]
  rw [show (assemble c f g - assemble m f g) i =
    -(∑ j, (c j - m j) • f j) - ∑ j ∈ Finset.univ.erase i, (c j - m j) • g i j by
      simp only [assemble, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; abel]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact add_le_add hs hp

theorem assemblyError (hc : ∀ i, |c i - m i| ≤ μ)
    (hm : ∀ i, m i ∈ Icc (0:ℝ) (1/1000))
    (hf : ∀ i, ‖f i‖ ≤ a) (hg : ∀ i k, i ≠ k → ‖g i k‖ ≤ b)
    (he : ∀ i, ‖f i - f' i‖ ≤ e) (hr : ∀ i k, i ≠ k → ‖g i k - g' i k‖ ≤ r) :
    ‖assemble c f g - assemble m f' g'‖ ≤ 3*(μ*a)+2*(μ*b)+(1003/1000*e+2/1000*r) := by
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (assemble m f g) _)
    (add_le_add (massChange hc hf hg) ?_)
  rw [assemble_sub]
  exact assemble_norm hm he hr

end SJSUAnalysis
end
