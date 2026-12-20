/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.EdgeBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Derivatives of the inverse-square force on a Cartesian line. -/

public section
noncomputable section
namespace SJSUAnalysis.Edge
variable {d : ℕ}

@[expose] def line (x y : Vec d) (t : ℝ) : Vec d := x + t • y

theorem line_coord (x y : Vec d) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s ↦ line x y s i) (y i) t := by
  simpa only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul,one_mul] using!
    (((hasDerivAt_id' t).mul_const (y i)).const_add (x i))

theorem dot_deriv (x y : Vec d) (t : ℝ) :
    HasDerivAt (fun s ↦ dot (line x y s) y) (sqLen y) t := by
  unfold dot sqLen
  apply HasDerivAt.fun_sum
  intro i _
  rw [sq]
  exact (line_coord x y t i).mul_const _

theorem len_deriv_sq (x y : Vec d) (t : ℝ) :
    HasDerivAt (fun s ↦ sqLen (line x y s)) (2*dot (line x y t) y) t := by
  unfold dot sqLen
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (line_coord x y t i).pow 2 using 1
  norm_num
  ring

theorem len_deriv (x y : Vec d) (t : ℝ) (ht : 0 < len (line x y t)) :
    HasDerivAt (fun s ↦ len (line x y s)) (dot (line x y t) y / len (line x y t)) t := by
  have hp : sqLen (line x y t) ≠ 0 := by
    rw [← len_sq]
    exact (sq_pos_of_pos ht).ne'
  have dh := (len_deriv_sq x y t).sqrt hp
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at dh
  exact dh

theorem M_deriv (x y : Vec d) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s ↦ M (line x y s) y i)
      (-3*sqLen y*line x y t i - dot (line x y t) y*y i) t := by
  have dh := (((dot_deriv x y t).const_mul (-3)).mul (line_coord x y t i)).add
    ((len_deriv_sq x y t).mul_const (y i))
  unfold M
  convert dh using 1
  ring

theorem gravity_deriv (κ : ℝ) (x y : Vec d) (t : ℝ) (ht : 0 < len (line x y t)) :
    HasDerivAt (fun s ↦ gravity κ (line x y s)) (jac κ (line x y t) y) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have dh := ((hasDerivAt_const t κ).div ((len_deriv x y t ht).pow 3)
    (pow_ne_zero _ ht.ne')).mul (line_coord x y t i)
  change HasDerivAt (fun s ↦ (κ / (len (line x y s)) ^ 3) * line x y s i)
    ((κ / (len (line x y t)) ^ 5) * M (line x y t) y i) t
  convert dh using 1
  unfold M
  rw [← len_sq]
  simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat]
  field_simp
  ring

theorem jac_deriv (κ : ℝ) (x y : Vec d) (t : ℝ) (ht : 0 < len (line x y t)) :
    HasDerivAt (fun s ↦ jac κ (line x y s) y) (hess κ (line x y t) y) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have dh := ((hasDerivAt_const t κ).div ((len_deriv x y t ht).pow 5)
    (pow_ne_zero _ ht.ne')).mul (M_deriv x y t i)
  change HasDerivAt (fun s ↦ (κ / (len (line x y s)) ^ 5) * M (line x y s) y i)
    ((κ / (len (line x y t)) ^ 7) * T (line x y t) y i) t
  convert dh using 1
  unfold M T
  rw [← len_sq (line x y t)]
  simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat]
  field_simp
  ring

end SJSUAnalysis.Edge
end
