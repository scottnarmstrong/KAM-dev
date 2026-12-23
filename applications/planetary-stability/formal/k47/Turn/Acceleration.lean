/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Accelerations relative to the stellar centre

All coordinates in this module use a quarter AU and 1/256 Julian year.
-/
@[expose] public section
noncomputable section
namespace K47N.Turn
open K47 K47.Log K47.Edge Set

def weight (i : Fin 4) : ℝ := if i = 0 then 0 else fractionB

def project (i : Fin 4) (q : Configuration 3) : Vec 3 :=
  q i - weight i • q 0

def cap (i : Fin 4) : ℝ := if i = 0 then 0.6 else 0.4

theorem cap_bounds (i : Fin 4) : 0 ≤ cap i ∧ cap i ≤ 0.6 := by
  unfold cap
  split <;> norm_num

theorem weight_bounds (i : Fin 4) : 0 ≤ weight i ∧ weight i < 0.27 := by
  unfold weight
  split <;> norm_num [fractionB,Data.masses]

theorem gravity_bound {r : ℝ} (pos : 0 < r) {q : Vec 3} (h : r ≤ len q) :
    ‖gravity Data.kappa q‖ ≤ (1/25)/r^2 := by
  have p := Data.parameters.grav
  have l := pos.trans_le h
  change ‖(Data.kappa / len q ^ 3) • q‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg p.1 (by positivity))]
  calc
    _ ≤ (1/25) / len q ^ 3 * len q := by
      have := p.1
      gcongr
      · exact p.2
      · exact norm_le_len q
    _ = (1/25) / len q ^ 2 := by field_simp
    _ ≤ _ := by gcongr

theorem weighted_sum {s : Finset (Fin 4)} {f : Fin 4 → Vec 3} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ s, ‖f i‖ ≤ b) :
    ‖∑ j ∈ s, Data.masses j • f j‖ ≤ 0.36*b := by
  have hc := Data.parameters.mass
  apply (norm_sum_le _ _).trans
  refine le_trans (Finset.sum_le_sum (g := fun j ↦ Data.masses j*b) fun j hj ↦ ?_) ?_
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc.nonneg j)]
    exact mul_le_mul_of_nonneg_left (h _ hj) (hc.nonneg j)
  rw [← Finset.sum_mul]
  have sub : ∑ j ∈ s, Data.masses j ≤ ∑ j, Data.masses j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ hc.nonneg j)
  exact mul_le_mul_of_nonneg_right (sub.trans (hc.total.trans (by norm_num))) hb

variable {q : Configuration 3}

theorem primary_floor (r : InBands q) (i : Fin 4) : 0.31 ≤ len (q i) := by
  have h : ∀ k : Fin 4, 310000 ≤ low k.val := by decide +kernel
  apply le_trans _ (r.solar i).1.le
  unfold lowerAU
  have : (310000:ℝ) ≤ low i.val := by exact_mod_cast h i
  linarith

theorem planet_floor (r : InBands q) (i : Fin 4) (h : i ≠ 0) : 1 ≤ len (q i) := by
  have p : ∀ k : Fin 4, k ≠ 0 → 1000000 ≤ low k.val := by decide +kernel
  apply le_trans _ (r.solar i).1.le
  unfold lowerAU
  have : (1000000:ℝ) ≤ low i.val := by exact_mod_cast p i h
  linarith

theorem pair_floor (r : InBands q) (i j : Fin 4) (h : i ≠ j) :
    0.79 ≤ len (q i - q j) := by
  have p : ∀ k l : Fin 4, k ≠ l → 790000 ≤ low (pairIndex k l) := by decide +kernel
  apply le_trans _ (r.pair i j h).1.le
  unfold lowerAU
  have : (790000:ℝ) ≤ low (pairIndex i j) := by exact_mod_cast p i j h
  linarith

theorem relative_bound (r : InBands q) (i : Fin 4) :
    ‖newton Data.kappa Data.masses q i‖ ≤ ‖gravity Data.kappa (q i)‖ + 0.174 := by
  have a := weighted_sum (s := Finset.univ) (f := fun j ↦ gravity Data.kappa (q j))
    (b := (1/25)/0.31^2) (by norm_num)
    (fun j _ ↦ gravity_bound (by norm_num) (primary_floor r j))
  have b := weighted_sum (s := Finset.univ.erase i)
    (f := fun j ↦ gravity Data.kappa (q i - q j))
    (b := (1/25)/0.79^2) (by norm_num)
    (fun j hj ↦ gravity_bound (by norm_num) (pair_floor r i j (Finset.mem_erase.mp hj).1.symm))
  unfold newton
  refine le_trans (norm_sub_le _ _) (le_trans (add_le_add_left (norm_sub_le _ _) _) ?_)
  rw [norm_neg]
  linarith only [a,b]

theorem acceleration_bound (r : InBands q) (i : Fin 4) :
    ‖project i (newton Data.kappa Data.masses q)‖ ≤ cap i := by
  have b : ‖newton Data.kappa Data.masses q 0‖ ≤ 0.6 := by
    have h := gravity_bound (by norm_num : (0:ℝ) < 0.31) (primary_floor r 0)
    linarith only [h,relative_bound r 0]
  by_cases e : i = 0
  · subst i
    simpa [project,weight,cap] using b
  have h := gravity_bound (by norm_num : (0:ℝ) < 1) (planet_floor r i e)
  unfold project
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_bounds i).1]
  have a := mul_le_mul (weight_bounds i).2.le b (norm_nonneg _) (by norm_num)
  rw [cap,ite_eq_right e]
  linarith only [h,relative_bound r i,a]

end K47N.Turn
end
end
