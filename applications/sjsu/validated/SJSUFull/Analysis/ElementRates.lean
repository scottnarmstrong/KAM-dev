/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Elements
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Derivatives of inverse axis and eccentricity vector in a perturbed
two-body equation. All derivatives can be one-sided.
-/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Edge
variable {d : ℕ} {s : Set ℝ} {t γ : ℝ} {q v : ℝ → Vec d} {a b : Vec d}

theorem dot_deriv (hq : HasDerivWithinAt q a s t) (hv : HasDerivWithinAt v b s t) :
    HasDerivWithinAt (fun z ↦ dot (q z) (v z)) (dot a (v t) + dot (q t) b) s t := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact (hasDerivWithinAt_pi.mp hq i).mul (hasDerivWithinAt_pi.mp hv i)

theorem sq_deriv (hq : HasDerivWithinAt q a s t) :
    HasDerivWithinAt (fun z ↦ sqLen (q z)) (2*dot (q t) a) s t := by
  have hh := dot_deriv hq hq
  simpa only [dot_self, dot_comm a (q t), ← two_mul] using hh

theorem len_deriv (hq : HasDerivWithinAt q a s t) (hp : 0 < len (q t)) :
    HasDerivWithinAt (fun z ↦ len (q z)) (dot (q t) a / len (q t)) s t := by
  have hh : sqLen (q t) ≠ 0 := by rw [← len_sq]; exact pow_ne_zero _ hp.ne'
  have dh := (sq_deriv hq).sqrt hh
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at dh
  exact dh

theorem reciprocal_deriv (hq : HasDerivWithinAt q a s t) (hp : 0 < len (q t)) (c : ℝ) :
    HasDerivWithinAt (fun z ↦ c / len (q z)) (-(c*dot (q t) a)/len (q t)^3) s t := by
  have dh := (hasDerivWithinAt_const t s c).div (len_deriv hq hp) hp.ne'
  convert dh using 1
  field_simp
  ring

@[expose] def perturb (γ : ℝ) (q a : Vec d) : Vec d := a + (γ/len q^3) • q
@[expose] def alphaRate (γ : ℝ) (v p : Vec d) : ℝ := -(2*dot v p)/γ
@[expose] def eccRate (γ : ℝ) (q v p : Vec d) : Vec d :=
  (1/γ) • ((dot v p • q - dot q p • v) + (dot p v • q - dot q v • p))

theorem alpha_deriv (hg : 0 < γ) (hq : HasDerivWithinAt q (v t) s t)
    (hv : HasDerivWithinAt v a s t) (hp : 0 < len (q t)) :
    HasDerivWithinAt (fun z ↦ alpha γ (q z) (v z))
      (alphaRate γ (v t) (perturb γ (q t) a)) s t := by
  have dh := (reciprocal_deriv hq hp 2).sub ((sq_deriv hv).div_const γ)
  convert dh using 1
  · rfl
  rw [alphaRate,perturb,dot_add_right,dot_smul_right,dot_comm (v t) (q t)]
  field_simp
  ring

theorem ecc_deriv (hg : 0 < γ) (hq : HasDerivWithinAt q (v t) s t)
    (hv : HasDerivWithinAt v a s t) (hp : 0 < len (q t)) :
    HasDerivWithinAt (fun z ↦ eccVec γ (q z) (v z))
      (eccRate γ (q t) (v t) (perturb γ (q t) a)) s t := by
  have du := ((sq_deriv hv).div_const γ).sub (reciprocal_deriv hq hp 1)
  have dw := (dot_deriv hq hv).div_const γ
  have dh := (du.smul hq).sub (dw.smul hv)
  convert dh using 1
  · rfl
  ext i
  simp only [eccRate,perturb,dot_add_right,dot_add,dot_smul_right,dot_smul,dot_self,
    dot_comm (v t) (q t),dot_comm a (v t),← len_sq (q t),Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
    smul_eq_mul]
  field_simp
  ring

end SJSUAnalysis.Orbital
end
