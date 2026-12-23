/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from KAM-dev at a5e39faadf1ac4d2cbb800853d2f1e0931060d0a for the spatial five-body problem.
-/
module
public import K47.Force
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A degree-independent rational formulation of the polynomial checks.
The conversion to real functions happens only after the finite tests. -/
@[expose] public section
noncomputable section
namespace K47.Coeff
open Set Polynomial K47 K47.Edge

abbrev Poly := Polynomial ℚ
abbrev Line (d : ℕ) := Fin d → Poly
abbrev Orbit (d : ℕ) := Fin 4 → Line d
abbrev Label (d : ℕ) := Fin 2 × Fin 4 × Fin d
abbrev Ratios := Fin 4 → ℚ
abbrev Plan (d : ℕ) := Label d → Orbit d

def value (t : ℝ) (p : Poly) := aeval t p
def size (h : ℚ) (p : Poly) : ℚ := ∑ k ∈ p.support, |p.coeff k| * h^k
def atLine {d : ℕ} (x : Line d) (t : ℝ) : Vec d := fun i ↦ value t (x i)
def square {d : ℕ} (x : Line d) : Poly := ∑ i, (x i)^2
def read {d : ℕ} (x : Orbit d) (t : ℝ) : Configuration d := fun i ↦ atLine (x i) t
def speed {d : ℕ} (x : Orbit d) : Orbit d := fun i a ↦ derivative (x i a)
def arc {d : ℕ} (x : Orbit d) (t : ℝ) : State d := (read x t,read (speed x) t)

variable {d : ℕ} {t : ℝ}

theorem size_bound (p : Poly) {h : ℚ} (ht : t ∈ Icc 0 (h:ℝ)) :
    |value t p| ≤ (size h p:ℝ) := by
  have hh : |t| ≤ (h:ℝ) := (abs_of_nonneg ht.1).trans_le ht.2
  rw [value,aeval_def,eval₂_eq_sum,Polynomial.sum_def,size,Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,Rat.cast_mul,Rat.cast_abs,Rat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh _) (abs_nonneg _)

theorem at_rat (p : Poly) (r : ℚ) : value r p = ((p.eval r : ℚ):ℝ) := by
  change p.eval₂ (algebraMap ℚ ℝ) (algebraMap ℚ ℝ r) = _
  rw [eval₂_at_apply]
  rfl

theorem at_constant (c : ℚ) : value t (C c) = (c:ℝ) := by
  rw [value,aeval_C]
  rfl

theorem value_square (x : Line d) : value t (square x) = sqLen (atLine x t) := by
  simp only [square,value,map_sum,map_pow,atLine,sqLen]

theorem signed_line (x y : Line d) :
    atLine (x-y) t = atLine x t - atLine y t := by
  funext i
  simp only [atLine,Pi.sub_apply,value,map_sub]

theorem read_deriv (x : Orbit d) (t : ℝ) : HasDerivAt (read x) (read (speed x) t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  exact fun a ↦ (x i a).hasDerivAt_aeval t

theorem arc_deriv (x : Orbit d) (t : ℝ) :
    HasDerivAt (arc x) ((arc x t).2,read (speed (speed x)) t) t :=
  (read_deriv x t).prodMk (read_deriv (speed x) t)

end K47.Coeff
end
end
