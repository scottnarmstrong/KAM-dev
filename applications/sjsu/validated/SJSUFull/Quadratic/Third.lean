/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.EdgeTaylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The third directional derivative along a single line of relative positions. -/

public section
noncomputable section
namespace SJSUQuadratic.Gravity
open SJSUAnalysis.Edge
variable {d : ℕ}

@[expose] def thirdNumerator (x y : Vec d) : Vec d :=
  fun i ↦ dot x y*(45*sqLen x*sqLen y-105*dot x y^2)*x i +
    (45*dot x y^2-9*sqLen x*sqLen y)*sqLen x*y i

@[expose] def third (κ : ℝ) (x y : Vec d) :=
  (κ/len x^9) • thirdNumerator x y

theorem T_deriv (x y : Vec d) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s ↦ T (line x y s) y i)
      (24*dot (line x y t) y*sqLen y*line x y t i +
       (3*dot (line x y t) y^2 - 9*sqLen (line x y t)*sqLen y)*y i) t := by
  have ha := (((dot_deriv x y t).pow 2).const_mul 15).sub
    (((len_deriv_sq x y t).const_mul 3).mul_const (sqLen y))
  have hb := (((len_deriv_sq x y t).const_mul (-6)).mul (dot_deriv x y t)).mul_const (y i)
  have hc := (ha.mul (line_coord x y t i)).add hb
  unfold T
  convert hc using 1
  norm_num
  ring

theorem hess_deriv (κ : ℝ) (x y : Vec d) (t : ℝ) (ht : 0 < len (line x y t)) :
    HasDerivAt (fun s ↦ hess κ (line x y s) y) (third κ (line x y t) y) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have dh := ((hasDerivAt_const t κ).div ((len_deriv x y t ht).pow 7)
    (pow_ne_zero _ ht.ne')).mul (T_deriv x y t i)
  change HasDerivAt (fun s ↦ (κ / (len (line x y s)) ^ 7) * T (line x y s) y i)
    ((κ / (len (line x y t)) ^ 9) * thirdNumerator (line x y t) y i) t
  convert dh using 1
  unfold T thirdNumerator
  rw [← len_sq (line x y t)]
  simp only [Pi.pow_apply,Pi.div_apply,Nat.cast_ofNat]
  field_simp
  ring

end SJSUQuadratic.Gravity
end
