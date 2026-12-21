/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Scalar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
Comparison between conservative block bounds and the values in one
step. The input and output radii need not be rounded to a common grid.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite.Scalar
variable {b h u v R : ℚ}

theorem slope_pos (hb : 0 ≤ b) : 0 ≤ slope b := by
  unfold slope
  positivity

theorem bend_pos (b : ℚ) (hh : 0 ≤ h) : 0 ≤ bend b h := by
  unfold bend
  positivity

theorem size_pos (hb : 0 ≤ b) (hh : 0 ≤ h) (hr : 0 ≤ R) : 0 ≤ size b h R := by
  unfold size
  have := slope_pos hb
  have := bend_pos b hh
  positivity

theorem cost_pos (hb : 0 ≤ b) (hh : 0 ≤ h) (hr : 0 ≤ R) : 0 ≤ cost b h R := by
  unfold cost
  have := slope_pos hb
  have := bend_pos b hh
  have := size_pos hb hh hr
  positivity

theorem jump_pos (hb : 0 ≤ b) (hh : 0 ≤ h) (hr : 0 ≤ R) : 0 ≤ jump b h R := by
  unfold jump
  have := cost_pos hb hh hr
  positivity

theorem slope_mono (h : b ≤ u) : slope b ≤ slope u := by
  unfold slope
  gcongr

theorem bend_mono (hb : 0 ≤ b) (h₁ : b ≤ u) (h₂ : h ≤ v) : bend b h ≤ bend u v := by
  have hp := slope_pos hb
  have hs := slope_mono h₁
  unfold bend
  gcongr

theorem size_mono (hb : 0 ≤ b) (hr : 0 ≤ R) (h₁ : b ≤ u) (h₂ : h ≤ v) :
    size b h R ≤ size u v R := by
  have hs := slope_mono h₁
  have he := bend_mono hb h₁ h₂
  unfold size
  gcongr

theorem cost_mono (hb : 0 ≤ b) (hh : 0 ≤ h) (hr : 0 ≤ R) (h₁ : b ≤ u) (h₂ : h ≤ v) :
    cost b h R ≤ cost u v R := by
  have hp := slope_pos hb
  have hb' := bend_pos b hh
  have hu := slope_pos (hb.trans h₁)
  have hv := bend_pos u (hh.trans h₂)
  have ht := size_pos hb hh hr
  have hs := slope_mono h₁
  have he := bend_mono hb h₁ h₂
  have hm := size_mono hb hr h₁ h₂
  unfold cost
  gcongr

theorem jump_mono (hb : 0 ≤ b) (hh : 0 ≤ h) (hr : 0 ≤ R) (h₁ : b ≤ u) (h₂ : h ≤ v) :
    jump b h R ≤ jump u v R := by
  have hm := cost_mono hb hh hr h₁ h₂
  unfold jump
  gcongr

end SJSUQuadratic.Finite.Scalar
end
