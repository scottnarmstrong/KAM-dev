/-
Copyright (c) 2026. All rights reserved.
Adapted from the SJSU assembly of edge forces.
-/
module
public import K47.EdgeTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
Sum the edge fields with their mass weights for any finite number of planets.
-/
public section
noncomputable section
namespace K47
open Edge Set
variable {n d : ℕ} {c : Fin n → ℝ} {κ : ℝ} {q : Positions n d}

/-- Lower bounds on squared lengths in the nominal polynomial, before displacement. -/
structure Distances (q : Positions n d) : Prop where
  solar : ∀ i, 92/1000 ≤ sqLen (q i)
  pair : ∀ i k, i ≠ k → 2630/10000 ≤ sqLen (q i - q k)

theorem Distances.solar_bound (hq : Distances q) (i : Fin n) :
    30/100 + 7/4 * (1/1000) ≤ len (q i) := by
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [len_sq]
  exact le_trans (by norm_num) (hq.solar i)

theorem Distances.pair_bound (hq : Distances q) {i k : Fin n} (hne : i ≠ k) :
    50/100 + 7/4 * (2/1000) ≤ len (q i - q k) := by
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [len_sq]
  exact le_trans (by norm_num) (hq.pair _ _ hne)

theorem pair_norm (u : Positions n d) (i k : Fin n) :
    ‖u i - u k‖ ≤ 2*‖u‖ :=
  (norm_sub_le _ _).trans ((add_le_add (norm_le_pi_norm u i)
    (norm_le_pi_norm u k)).trans_eq (two_mul _).symm)

theorem pair_small {u : Positions n d} (h : ‖u‖ ≤ 1/1000) (i k : Fin n) :
    ‖u i - u k‖ ≤ 2/1000 := (pair_norm _ _ _).trans (by linarith only [h])

abbrev Mutual (n d : ℕ) := Fin n → Fin n → Vec d

/-- Assembly at the level of a configuration. -/
@[expose] def assemble (c : Fin n → ℝ) (f : Positions n d) (g : Mutual n d) :
    Positions n d :=
  fun i ↦ -f i - (∑ j, c j • f j) - ∑ j ∈ Finset.univ.erase i, c j • g i j

theorem assemble_sub (f h : Positions n d) (g k : Mutual n d) :
    assemble c f g - assemble c h k = assemble c (f-h) (g-k) := by
  ext i : 1
  simp only [assemble, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  abel

/-- All indirect terms are bounded using the total planetary mass. -/
structure MassBound (c : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  total : ∑ i, c i ≤ 1800/5000

theorem assemble_norm {f : Positions n d} {g : Mutual n d} {a b : ℝ}
    (hc : MassBound c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ i, ‖f i‖ ≤ a) (hg : ∀ i k, i ≠ k → ‖g i k‖ ≤ b) :
    ‖assemble c f g‖ ≤ 6800/5000*a + 1800/5000*b := by
  have aux {w : Vec d} {m : ℝ} (j : Fin n) (hw : ‖w‖ ≤ m) : ‖c j • w‖ ≤ c j*m := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc.nonneg j)]
    exact mul_le_mul_of_nonneg_left hw (hc.nonneg j)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hs : ‖∑ j, c j • f j‖ ≤ 1800/5000*a := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (g := fun j ↦ c j*a) fun j _ ↦ aux j (hf j)).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hc.total ha
  have hp : ‖∑ j ∈ Finset.univ.erase i, c j • g i j‖ ≤ 1800/5000*b := by
    apply (norm_sum_le _ _).trans
    refine le_trans (Finset.sum_le_sum (g := fun j ↦ c j*b)
      (fun j hj ↦ aux j (hg i j (Finset.mem_erase.mp hj).1.symm))) ?_
    rw [← Finset.sum_mul]
    have sub : ∑ j ∈ Finset.univ.erase i, c j ≤ ∑ j, c j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ ↦ hc.nonneg j)
    exact mul_le_mul_of_nonneg_right (sub.trans hc.total) hb
  unfold assemble
  refine le_trans (norm_sub_le _ _) (le_trans (add_le_add_left (norm_sub_le _ _) _) ?_)
  rw [norm_neg]
  linarith only [hf i, hs, hp]

@[expose] def newtonJac (κ : ℝ) (c : Fin n → ℝ) (q u : Positions n d) : Positions n d :=
  assemble c (fun i ↦ jac κ (q i) (u i))
    (fun i k ↦ jac κ (q i - q k) (u i - u k))

theorem newton_def (κ : ℝ) (c : Fin n → ℝ) (q : Positions n d) :
    newton κ c q = assemble c (fun i ↦ gravity κ (q i))
    (fun i k ↦ gravity κ (q i - q k)) := rfl

end K47
end
end
