/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.WeightProbe
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The three scalar Jacobian probes on a symmetric two by two matrix
control the full error on every direction of the tangent space. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis SJSUAnalysis.Edge

abbrev TwoMatrix := Fin 2 → Fin 2 → List Int
@[expose] def factor (q : Vec 2) (i k : Fin 2) : ℝ :=
  if i = k then sqLen q - 3*q i*q k else -3*q i*q k

@[expose] def factorInt (d : Line) (i k : Fin 2) : ℤ :=
  if i = k then square d - 3*d i*d k else -3*d i*d k

@[expose] def action (j : TwoMatrix) (t : ℝ) (u : Vec 2) : Vec 2 :=
  fun i ↦ actual (j i 0) 96 t*u 0 + actual (j i 1) 96 t*u 1

@[expose] def edgePath (x v : Plane) (w : List Int) (j : TwoMatrix) : EdgeData 2 :=
  ⟨radialPath x v w,action j⟩

@[expose] def jacProbe (d : Line) (w : List Int) (j : TwoMatrix) (i k : Fin 2) :=
  jacobian (square d) (pack w) (pack (j i k)) (factorInt d i k)

variable {x v : Plane} {d u z : Line} {w : List Int} {j : TwoMatrix} {κ : ℝ} {m : ℤ}
variable {star : Bool}

theorem factor_code (seg : Segment x v d u z) (i k : Fin 2) :
    Code (fun t ↦ factor (x t) i k) (factorInt d i k) 148 320 (2^349) := by
  by_cases h : i = k
  · have h₁ := seg.squares.sub (((seg.pos i).times 3).mul (seg.pos k))
    simp only [Int.cast_ofNat] at h₁
    simp only [factor,factorInt,ite_eq_left h]
    exact h₁.cap (by decide +kernel)
  have h₁ := ((seg.pos i).times (-3)).mul (seg.pos k)
  simp only [Int.cast_neg,Int.cast_ofNat] at h₁
  simp only [factor,factorInt,ite_eq_right h]
  exact h₁.cap (by decide +kernel)

theorem factor_action (q u : Vec 2) (i : Fin 2) :
    M q u i = factor q i 0*u 0 + factor q i 1*u 1 := by
  fin_cases i <;> norm_num [M,dot,Fin.sum_univ_two,factor] <;> ring

theorem jac_entry (seg : Segment x v d u z) (hw : checked w 72 162 = true)
    (i k : Fin 2) (hj : checked (j i k) 42 99 = true) (h : jacProbe d w j i k = true)
    {t : ℝ} (ht : t ∈ window) :
    |sqLen (x t)*actual (j i k) 96 t - actual w 160 t*factor (x t) i k| ≤
      221/2^72 := by
  have hh := ((seg.squares.mul (Code.checked_num 96 hj)).promote 64).sub
    ((Code.checked_num 160 hw).mul (factor_code seg i k))
  have he := hh.error (by decide +kernel) 72 (by decide) (by decide +kernel) h (window_abs ht)
  exact he.trans (by norm_num)

theorem jac_action (seg : Segment x v d u z) (hw : checked w 72 162 = true)
    (hj : ∀ i k, checked (j i k) 42 99 = true)
    (h : ∀ i k, jacProbe d w j i k = true)
    {t : ℝ} (ht : t ∈ window) (y : Vec 2) :
    ‖sqLen (x t) • action j t y - actual w 160 t • M (x t) y‖ ≤
      planarTolerance.jacobian * ‖y‖ := by
  have hh : 0 ≤ planarTolerance.jacobian := by norm_num [planarTolerance]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hh (norm_nonneg y))).mpr
  intro i
  rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Real.norm_eq_abs]
  let r (k : Fin 2) := sqLen (x t)*actual (j i k) 96 t - actual w 160 t*factor (x t) i k
  have hb (k : Fin 2) : |r k*y k| ≤ 221/2^72*‖y‖ := by
    rw [abs_mul]
    apply mul_le_mul (jac_entry seg hw i k (hj i k) (h i k) ht) _ (abs_nonneg _) (by norm_num)
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm y k
  have he : sqLen (x t)*action j t y i - actual w 160 t*M (x t) y i =
      r 0*y 0 + r 1*y 1 := by
    rw [action,factor_action]
    dsimp [r]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hb 0) (hb 1)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [planarTolerance]) (norm_nonneg _)

theorem edge_pass (seg : Segment x v d u z)
    (hk : κ ∈ Icc (39:ℝ) 40) (hm : |κ - (m:ℝ)/2^160| ≤ 1/2^160)
    (hw : checked w 72 162 = true) (test : radialProbe d u z w m star = true)
    (hj : ∀ i k, checked (j i k) 42 99 = true)
    (h : ∀ i k, jacProbe d w j i k = true) :
    EdgeTest κ planarTolerance (lower star) x (edgePath x v w j) :=
  ⟨radial_pass seg hk hm hw test,fun _ ht ↦ jac_action seg hw hj h ht⟩

end SJSUPacked
end
