/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The acceleration defect on a quadratic chart starts at degree three
after the three separately controlled residuals.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cross {Z : Quad E} {u v : E} {a b : ℝ} (h : Bounded Z 1)
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖Z (u+v) (u+v) - Z u u‖ ≤ 2*a*b + b^2 := by
  have he : Z (u+v) (u+v) - Z u u = Z u v + Z v u + Z v v := by
    rw [map_add Z,add_apply,map_add,map_add]
    abel
  have bound {x y : E} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
      ‖Z x y‖ ≤ r*s := by
    have hh := h.bound x y
    rw [one_mul] at hh
    exact hh.trans (mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg _).trans hx))
  rw [he]
  have h₁ := (norm_add_le _ _).trans (add_le_add (bound hu hv) (bound hv hu))
  refine (norm_add_le _ _).trans ((add_le_add h₁ (bound hv hv)).trans ?_)
  exact le_of_eq (by ring)

namespace Trial

@[expose] def size (B H D L R : ℝ) := slope B D * R + curve B H D L * R^2

@[expose] def cost (ε D L B H R : ℝ) :=
  ε+D*R+L*R^2+2*slope B D*curve B H D L*R^3+(curve B H D L)^2*R^4+
    2*(size B H D L R)^3

@[expose] def offset (j : Trial E) (w : E × E) (t : ℝ) := j.frame t w + j.bend t w w

@[expose] def offsetAccel (j : Trial E) (w : E × E) (t : ℝ) :=
  j.frameAccel t w + j.curveAccel t w

namespace Good
variable {j : Trial E} {A : E → E} {ε D L B H R : ℝ} {w : E × E}
variable (g : Good j A ε D L B H)
include g

theorem cost_nonneg (hr : 0 ≤ R) : 0 ≤ cost ε D L B H R := by
  have he := g.linearTest.ε_nonneg
  have hd := g.linearTest.D_nonneg
  have hl := g.Lpos
  obtain ⟨hy,hz⟩ := g.positive
  unfold cost size
  positivity

theorem offset_size (hw : ‖w‖ ≤ R) {t : ℝ} (ht : t ∈ window) :
    ‖(j.offset w t).1‖ ≤ size B H D L R :=
  (norm_add_le _ _).trans (add_le_add (g.first_at hw ht) (g.second_at hw ht))

theorem offset_deriv (w : E × E) {t : ℝ} (ht : t ∈ window) :
    HasDerivWithinAt (j.offset w) ((j.offset w t).2,j.offsetAccel w t) window t :=
  (g.linearTest.frameDeriv t ht w).add (g.derivative t ht w)

theorem residual (hw : ‖w‖ ≤ R) (hsize : size B H D L R ≤ 1/100)
    {t : ℝ} (ht : t ∈ window) :
    ‖A ((j.center t).1 + (j.offset w t).1) - j.accel t - j.offsetAccel w t‖ ≤
      cost ε D L B H R := by
  let u := (j.frame t w).1
  let v := (j.bend t w w).1
  let f := A ((j.center t).1 + (u+v)) - j.accel t
  let q := j.quadratic t
  let l := j.linear t
  have hh : ‖u+v‖ ≤ size B H D L R := g.offset_size hw ht
  have hc := (g.cubic t ht _ (hh.trans hsize)).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 3) (by norm_num)) _)
  have hl := (g.linearTest.variation t ht w).trans
    (mul_le_mul_of_nonneg_left hw g.linearTest.D_nonneg)
  have hq := (g.defect t ht w).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) g.Lpos)
  have hm := cross (g.second t ht) (g.first_at hw ht) (g.second_at hw ht)
  have he : f - (j.frameAccel t w + j.curveAccel t w) =
      (f-l (u+v)-q (u+v) (u+v)) + (l u-j.frameAccel t w) +
      (l v+q u u-j.curveAccel t w) + (q (u+v) (u+v)-q u u) := by
    rw [map_add l]
    abel
  change ‖f - (j.frameAccel t w + j.curveAccel t w)‖ ≤ _
  rw [he]
  have ht₁ := (norm_add_le _ _).trans (add_le_add hc hl)
  have ht₂ := (norm_add_le _ _).trans (add_le_add ht₁ hq)
  refine (norm_add_le _ _).trans ((add_le_add ht₂ hm).trans ?_)
  exact le_of_eq (by unfold cost; ring)

end Good
end Trial
end SJSUQuadratic
end
