/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalRadial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A rational test per Jacobian row implies the operator estimate. -/
public section
noncomputable section
namespace SJSURational
open Set Polynomial SJSUAnalysis SJSUAnalysis.Edge
variable {d : ℕ} {a : Limits} {m L : ℚ} {κ t : ℝ} {x : Line d} {b : Auxiliary d}

@[expose] def jacError (x : Line d) (b : Auxiliary d) (i j : Fin d) : Poly :=
  square x*b.J i j - b.W*((if i = j then square x else 0)-3*x j*x i)

structure EdgeCheck (a : Limits) (m L : ℚ) (x : Line d) (b : Auxiliary d) : Prop where
  S : RadialTest a m L x b
  J : ∀ i, ∑ j, size (jacError x b i j) ≤ a.jacobian

@[expose] def applyJ (b : Auxiliary d) (t : ℝ) (u : Vec d) : Vec d :=
  fun i ↦ ∑ j, value t (b.J i j)*u j

@[expose] def data (b : Auxiliary d) : EdgeData d := ⟨radial b,applyJ b⟩

theorem size_nonneg (p : Poly) : 0 ≤ size p :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (by positivity)

theorem weighted_sum {ι : Type*} [Fintype ι] {z : ι → ℝ} {r : ℝ} {l : ℚ}
    (p : ι → Poly) (test : ∑ i, size (p i) ≤ l)
    (ht : t ∈ window) (hr : 0 ≤ r) (hz : ∀ j, |z j| ≤ r) :
    |∑ j, value t (p j)*z j| ≤ (l:ℝ)*r := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).mpr test) hr)
  rw [Rat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul (size_bound _ ht) (hz i) (abs_nonneg _) (by exact_mod_cast size_nonneg _)

theorem jac_error_entry (x : Line d) (b : Auxiliary d) (t : ℝ) (u : Vec d) (i : Fin d) :
    (sqLen (atLine x t) • applyJ b t u - value t b.W • M (atLine x t) u) i =
      ∑ j, value t (jacError x b i j) * u j := by
  have he (j : Fin d) : value t (jacError x b i j) * u j =
      sqLen (atLine x t) * (value t (b.J i j) * u j) -
       value t b.W * ((if i = j then sqLen (atLine x t)*u j else 0)
         + (-3*(atLine x t j*u j))*atLine x t i) := by
    have hx := sq (t := t) x
    rw [value] at hx
    unfold jacError
    split <;> simp only [value,map_sub,map_mul,map_ofNat,map_zero]
    all_goals rw [hx]; dsimp [atLine,value]; ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.sum_mul]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,applyJ,M,dot]
  ring

theorem EdgeCheck.sound (h : EdgeCheck a m L x b) (near : |κ - m| ≤ (a.mass:ℝ))
    (hk : κ ∈ Icc (39:ℝ) 40) (small : a.mass ≤ 1) (hj : 0 ≤ a.jacobian) :
    EdgeTest κ (realLimits a) L (atLine x) (data b) := by
  refine ⟨h.S.sound near hk small,?_⟩
  intro t ht u
  have ha : 0 ≤ (realLimits a).jacobian := Rat.cast_nonneg.mpr hj
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg ha (norm_nonneg u))).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |(sqLen (atLine x t) • applyJ b t u - value t b.W • M (atLine x t) u) i| ≤ _
  rw [jac_error_entry]
  exact weighted_sum _ (h.J i) ht (norm_nonneg u)
    fun j ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u j

end SJSURational
end
