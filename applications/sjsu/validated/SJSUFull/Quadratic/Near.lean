/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Bands
public import SJSUFull.Quadratic.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Sensitivity of the reciprocal distance, squared speed and scalar
product on the larger vertex neighborhood. All vectors are planar.
-/

public section
noncomputable section
namespace SJSUQuadratic.Orbits
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Edge
variable {x q y v : Vec 2} {γ η ψ : ℝ}

@[expose] def tol : ℝ := 1/10^7

theorem tol_pos : 0 < tol := by norm_num [tol]

theorem diff_length (x q : Vec 2) : |len x - len q| ≤ 2*‖x-q‖ := by
  have ha := triangle q (x-q)
  rw [add_sub_cancel] at ha
  have hb := sublower (by decide : 2 ≤ 3) q (x-q)
  rw [add_sub_cancel] at hb
  have hc := len_le_norm (by decide : 2 ≤ 3) (x-q)
  exact abs_le.mpr (by constructor <;> linarith only [ha,hb,hc,norm_nonneg (x-q)])

theorem dot_abs (x y : Vec 2) : |dot x y| ≤ len x * len y := by
  apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg _) (len_nonneg _))
  rw [sq_abs,mul_pow,len_sq,len_sq]
  exact cauchy x y

structure Close (q v x y : Vec 2) : Prop where
  dx : ‖x-q‖ ≤ tol
  dy : ‖y-v‖ ≤ tol
  ql : 4 ≤ len q
  qh : len q ≤ 33
  vh : len v ≤ 7
  xl : 3 ≤ len x
  xh : len x ≤ 34
  yh : len y ≤ 8

theorem close_of_obs (h : Observation γ q v η ψ)
    (hx : ‖x-q‖ ≤ tol) (hy : ‖y-v‖ ≤ tol) : Close q v x y := by
  have ha : 4 ≤ len q :=
    le_of_sq_le_sq (by rw [len_sq]; exact h.position.1.trans' (by norm_num)) (len_nonneg _)
  have hb : len q ≤ 33 :=
    le_of_sq_le_sq (by rw [len_sq]; exact h.position.2.trans (by norm_num)) (by norm_num)
  have hc : len v ≤ 7 :=
    le_of_sq_le_sq (by rw [len_sq]; exact h.speed.trans (by norm_num)) (by norm_num)
  have h₁ := abs_le.mp (diff_length x q)
  have h₂ := abs_le.mp (diff_length y v)
  unfold tol at hx hy
  exact ⟨hx,hy,ha,hb,hc,by linarith only [h₁.1,ha,hx],by linarith only [h₁.2,hb,hx],
    by linarith only [h₂.2,hc,hy]⟩

namespace Close
variable (h : Close q v x y)
include h

theorem radius : |1/len x - 1/len q| ≤ tol/6 := by
  have hp : 0 < len x := lt_of_lt_of_le (by norm_num) h.xl
  have hg : 0 < len q := lt_of_lt_of_le (by norm_num) h.ql
  have he : 1/len x - 1/len q = (len q-len x)/(len x*len q) := by field_simp
  have hz : 12 ≤ len x*len q :=
    (show (12:ℝ) = 3*4 by norm_num).le.trans (mul_le_mul h.xl h.ql (by norm_num) hp.le)
  rw [he,abs_div,abs_of_pos (mul_pos hp hg),abs_sub_comm]
  apply (div_le_iff₀ (mul_pos hp hg)).mpr
  linarith only [diff_length x q,h.dx,mul_le_mul_of_nonneg_left hz tol_pos.le]

theorem squared_speed : |sqLen y - sqLen v| ≤ 30*tol := by
  have hd := (diff_length y v).trans (mul_le_mul_of_nonneg_left h.dy (by norm_num))
  have hs : len y+len v ≤ 15 := by linarith only [h.vh,h.yh]
  rw [← len_sq y,← len_sq v,sq_sub_sq,abs_mul,abs_of_nonneg
    (add_nonneg (len_nonneg _) (len_nonneg _))]
  exact (mul_le_mul hs hd (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem product : |dot x y - dot q v| ≤ 82*tol := by
  have hp := tol_pos
  have ha : len (x-q) ≤ 2*tol := by
    linarith only [len_le_norm (by decide : 2 ≤ 3) (x-q),h.dx,hp]
  have hb : len (y-v) ≤ 2*tol := by
    linarith only [len_le_norm (by decide : 2 ≤ 3) (y-v),h.dy,hp]
  have h₁ := (dot_abs (x-q) y).trans
    (mul_le_mul ha h.yh (len_nonneg _) (by positivity))
  have h₂ := (dot_abs q (y-v)).trans
    (mul_le_mul h.qh hb (len_nonneg _) (by norm_num))
  have he : dot x y - dot q v = dot (x-q) y + dot q (y-v) := by
    simp only [dot,Pi.sub_apply,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Close
end SJSUQuadratic.Orbits
end
