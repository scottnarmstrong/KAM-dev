/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.EdgeTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
The aggregation of six edge fields with the actual mass weights.
The planet index runs through a type of cardinality three.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Edge Set
variable {d : ℕ} {c : Fin 3 → ℝ} {κ : ℝ} {q : Configuration d}

/-- Lower bounds on squared lengths in the nominal polynomial, before displacement. -/
structure Distances (q : Configuration d) : Prop where
  solar : ∀ i, 20165/1000 ≤ sqLen (q i)
  pair : ∀ i k, i ≠ k → 4999/1000 ≤ sqLen (q i - q k)

theorem Distances.solarBound (hq : Distances q) (i : Fin 3) :
    22/5 + 7/4 * (1/100) ≤ len (q i) := by
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [len_sq]
  exact le_trans (by norm_num) (hq.solar i)

theorem Distances.pairBound (hq : Distances q) {i k : Fin 3} (hne : i ≠ k) :
    11/5 + 7/4 * (2/100) ≤ len (q i - q k) := by
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [len_sq]
  exact le_trans (by norm_num) (hq.pair _ _ hne)

theorem Distances.apart (hq : Distances q) (hd : d ≤ 3) : Apart q (21/10) (11/10) := by
  constructor
  · intro i
    linarith only [hq.solarBound i, len_le_norm hd (q i)]
  · intro i k ne
    linarith only [hq.pairBound ne, len_le_norm hd (q i - q k)]

theorem pair_norm (u : Configuration d) (i k : Fin 3) :
    ‖u i - u k‖ ≤ 2*‖u‖ :=
  (norm_sub_le _ _).trans ((add_le_add (norm_le_pi_norm u i)
    (norm_le_pi_norm u k)).trans_eq (two_mul _).symm)

theorem pair_small {u : Configuration d} (h : ‖u‖ ≤ 1/100) (i k : Fin 3) :
    ‖u i - u k‖ ≤ 2/100 := (pair_norm _ _ _).trans (by linarith only [h])

abbrev Mutual (d : ℕ) := Fin 3 → Fin 3 → Vec d

/-- Assembly at the level of a configuration. -/
@[expose] def assemble (c : Fin 3 → ℝ) (f : Configuration d) (g : Mutual d) :
    Configuration d :=
  fun i ↦ -f i - (∑ j, c j • f j) - ∑ j ∈ Finset.univ.erase i, c j • g i j

theorem assemble_sub (f h : Configuration d) (g k : Mutual d) :
    assemble c f g - assemble c h k = assemble c (f-h) (g-k) := by
  ext i : 1
  simp only [assemble, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  abel

theorem assemble_norm {f : Configuration d} {g : Mutual d} {a b : ℝ}
    (hc : ∀ i, c i ∈ Icc (0:ℝ) (1/1000))
    (hf : ∀ i, ‖f i‖ ≤ a) (hg : ∀ i k, i ≠ k → ‖g i k‖ ≤ b) :
    ‖assemble c f g‖ ≤ 1003/1000*a + 2/1000*b := by
  have ha := (norm_nonneg _).trans (hf 0)
  have hb := (norm_nonneg _).trans (hg 0 1 (by decide))
  have aux {w : Vec d} {m : ℝ} (j : Fin 3) (hw : ‖w‖ ≤ m) : ‖c j • w‖ ≤ 1/1000*m := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc j).1]
    exact mul_le_mul (hc j).2 hw (norm_nonneg _) (by norm_num)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hs : ‖∑ j, c j • f j‖ ≤ 3*(1/1000*a) := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (g := fun _ ↦ 1/1000*a) fun j _ ↦ aux j (hf j)).trans
    simp
  have hp : ‖∑ j ∈ Finset.univ.erase i, c j • g i j‖ ≤ 2*(1/1000*b) := by
    apply (norm_sum_le _ _).trans
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 1/1000*b)
      (fun j hj ↦ aux j (hg i j (Finset.mem_erase.mp hj).1.symm))) ?_
    simp [Finset.card_erase_of_mem]
  unfold assemble
  refine le_trans (norm_sub_le _ _) (le_trans (add_le_add_left (norm_sub_le _ _) _) ?_)
  rw [norm_neg]
  linarith only [hf i, hs, hp]

@[expose] def newtonJac (κ : ℝ) (c : Fin 3 → ℝ) (q u : Configuration d) : Configuration d :=
  assemble c (fun i ↦ jac κ (q i) (u i))
    (fun i k ↦ jac κ (q i - q k) (u i - u k))

theorem newton_def (κ : ℝ) (c : Fin 3 → ℝ) (q : Configuration d) :
    newton κ c q = assemble c (fun i ↦ gravity κ (q i))
    (fun i k ↦ gravity κ (q i - q k)) := rfl

end SJSUAnalysis
end
