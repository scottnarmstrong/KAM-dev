/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Reach
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Planetary perturbations along the enclosed motion

The central acceleration of planet i uses the sum of the Sun's mass
and its own. The remaining forces include the acceleration of the Sun
by every other planet. The units are AU and Julian years.
-/
@[expose] public section
noncomputable section
namespace SS9.ExtendedAxis
open Edge Bands

def muSun : ℝ := 32^2 * Data.kappa
def mu (i : Fin 9) : ℝ := muSun * (1 + Data.masses i)

theorem solar_constants : 39 ≤ muSun ∧ muSun ≤ 40 := by
  norm_num [muSun,Data.kappa]

theorem mu_bounds (i : Fin 9) : 39 ≤ mu i ∧ mu i ≤ 41 := by
  have H := Data.parameters.mass
  have h := H.nonneg i
  have a : Data.masses i ≤ 7/5000 := (Finset.single_le_sum (f := Data.masses)
    (fun j _ ↦ H.nonneg j) (Finset.mem_univ i)).trans H.total
  unfold mu
  exact ⟨le_trans (by norm_num) (mul_le_mul solar_constants.1
    (show (1:ℝ) ≤ 1 + Data.masses i by linarith only [h]) (by norm_num)
      (by linarith only [solar_constants.1])),
    le_trans (mul_le_mul solar_constants.2 (add_le_add_right a 1) (by positivity)
      (by norm_num)) (by norm_num)⟩

/-- Distances from planet j to every other planet, in millionths of an AU. -/
def minimum : ℕ → ℕ
  | 0 | 3 => 160000
  | 1 | 2 => 150000
  | 4 | 5 => 2100000
  | 7 => 6000000
  | _ => 5000000

def closeBound (j : Fin 9) : ℝ := (minimum j.val:ℝ)/10^6

theorem close_pos (j : Fin 9) : 0 < closeBound j := by
  fin_cases j <;> norm_num [closeBound,minimum]

theorem sun_pos (j : Fin 9) : 0 < lowerAU j.val := by
  fin_cases j <;> norm_num [lowerAU,low]

theorem cases_checked : ∀ i j : Fin 9, i ≠ j →
    minimum j.val ≤ low (pairIndex i j) ∨ minimum j.val + high i.val ≤ low j.val ∨
    minimum j.val + high j.val ≤ low i.val := by decide +kernel

theorem len_neg (x : Vec 3) : len (-x) = len x := by
  simp only [len,sqLen,Pi.neg_apply,neg_sq]

theorem gap_of_guard {q : Configuration 3} (v : InBands q) {i j : Fin 9} (h : i ≠ j)
    {d : ℕ} (test : d ≤ low (pairIndex i j) ∨ d + high i.val ≤ low j.val ∨
      d + high j.val ≤ low i.val) : (d:ℝ)/10^6 ≤ len (q i - q j) := by
  rcases test with pair | left | right
  · have l : (d:ℝ) ≤ low (pairIndex i j) := by exact_mod_cast pair
    exact (div_le_div_of_nonneg_right l (by norm_num)).trans (v.pair i j h).1.le
  · have l : (d:ℝ) + high i.val ≤ low j.val := by exact_mod_cast left
    have H := triangle (q j - q i) (q i)
    rw [sub_add_cancel,← neg_sub (q i) (q j),len_neg] at H
    have a := (v.solar i).2
    have b := (v.solar j).1
    unfold upperAU at a
    unfold lowerAU at b
    linarith only [l,H,a,b]
  · have l : (d:ℝ) + high j.val ≤ low i.val := by exact_mod_cast right
    have H := triangle (q i - q j) (q j)
    rw [sub_add_cancel] at H
    have a := (v.solar j).2
    have b := (v.solar i).1
    unfold upperAU at a
    unfold lowerAU at b
    linarith only [l,H,a,b]

theorem gap {q : Configuration 3} (v : InBands q) {i j : Fin 9} (h : i ≠ j) :
    closeBound j ≤ len (q i - q j) := by
  exact gap_of_guard v h (cases_checked i j h)

def allowance (j : Fin 9) : ℝ :=
  Data.masses j * (40/(lowerAU j.val)^2 + 40/(closeBound j)^2)

theorem allowance_nonneg (j : Fin 9) : 0 ≤ allowance j :=
  mul_nonneg (Data.parameters.mass.nonneg j) (by positivity)

theorem perturbation : ∑ j, allowance j ≤ 1/40 := by
  norm_num [allowance,Data.masses,lowerAU,low,closeBound,minimum,Fin.sum_univ_succ]

theorem dot_bound (v x : Vec 3) : |dot v x| ≤ len v * len x := by
  apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg _) (len_nonneg _))
  rw [sq_abs,mul_pow,len_sq,len_sq]
  exact cauchy v x

theorem central_bound {d : ℝ} (pos : 0 < d) {x : Vec 3} (atLeast : d ≤ len x) (v : Vec 3) :
    |dot v (gravity muSun x)| ≤ 40/d^2 * len v := by
  have hx := pos.trans_le atLeast
  have hp := (show (0:ℝ) < 39 by norm_num).trans_le solar_constants.1
  have hv := len_nonneg v
  have eq : dot v (gravity muSun x) = muSun/len x^3 * dot v x := by
    change dot v ((muSun/len x^3) • x) = _
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
  rw [eq,abs_mul,abs_of_pos (by positivity : 0 < muSun/len x^3)]
  refine (mul_le_mul_of_nonneg_left (dot_bound v x) (by positivity)).trans ?_
  have h : muSun/len x^2 ≤ 40/d^2 := div_le_div₀ (by norm_num) solar_constants.2
    (sq_pos_of_pos pos) (pow_le_pow_left₀ pos.le atLeast 2)
  exact (le_of_eq (show muSun/len x^3*(len v*len x) = muSun/len x^2*len v by field_simp)).trans
    (mul_le_mul_of_nonneg_right h hv)

def disturbing (q : Configuration 3) (i : Fin 9) : Vec 3 :=
  ∑ j ∈ Finset.univ.erase i, Data.masses j •
    (gravity muSun (q j) + gravity muSun (q i - q j))

theorem central_decomposition (q : Configuration 3) (i : Fin 9) :
    acceleration q i = -gravity (mu i) (q i) - disturbing q i := by
  have h : gravity (mu i) (q i) =
      gravity muSun (q i) + Data.masses i • gravity muSun (q i) := by
    unfold gravity mu
    rw [smul_smul,← add_smul]
    congr 1
    ring
  change -gravity muSun (q i) - (∑ j, Data.masses j • gravity muSun (q j)) -
    (∑ j ∈ Finset.univ.erase i, Data.masses j • gravity muSun (q i - q j)) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),h]
  simp only [disturbing,smul_add,Finset.sum_add_distrib,sub_eq_add_neg,neg_add_rev]
  abel

theorem work_of_sum {q : Configuration 3} (good : InBands q) (i : Fin 9) (v : Vec 3)
    {D : Fin 9 → ℝ} (pos : ∀ j, 0 < D j)
    (bound : ∀ j, i ≠ j → D j ≤ len (q i - q j))
    {m : ℝ} (total : ∑ j, Data.masses j * (40/(lowerAU j.val)^2 + 40/(D j)^2) ≤ m) :
    |dot v (disturbing q i)| ≤ m * len v := by
  let A (j : Fin 9) := Data.masses j * (40/(lowerAU j.val)^2 + 40/(D j)^2)
  let f (j : Fin 9) := Data.masses j *
    (dot v (gravity muSun (q j)) + dot v (gravity muSun (q i - q j)))
  have e : dot v (disturbing q i) = ∑ j ∈ Finset.univ.erase i, f j := by
    simp only [dot,disturbing,Finset.sum_apply,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold f dot
    simp only [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [e]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ j ∈ Finset.univ.erase i, A j * len v) ?_ ?_
  · apply Finset.sum_le_sum
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1.symm
    unfold f
    rw [abs_mul,abs_of_nonneg (Data.parameters.mass.nonneg j)]
    have p := central_bound (sun_pos j) (good.solar j).1.le v
    have u := central_bound (pos j) (bound j ne) v
    unfold A
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add p u))
      (Data.parameters.mass.nonneg j)
  · rw [← Finset.sum_mul]
    have s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
      (f := A) (fun j _ _ ↦ mul_nonneg (Data.parameters.mass.nonneg j) (by positivity))
    exact mul_le_mul_of_nonneg_right (s.trans total) (len_nonneg _)

theorem work {q : Configuration 3} (good : InBands q) (i : Fin 9) (v : Vec 3) :
    |dot v (disturbing q i)| ≤ 1/40 * len v := by
  exact work_of_sum good i v close_pos (fun _ ne ↦ gap good ne) perturbation

end SS9.ExtendedAxis
end
end
