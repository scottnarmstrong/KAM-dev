/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Defect
import Mathlib.Tactic.Linarith

/-!
Comparison to one exact solution on a step. The initial displacement
from the curved prediction is zero, both in position and in velocity.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Trial.Good
variable {j : Trial E} {A : E → E} {ε D L B H R : ℝ} {w : E × E}
variable {z : ℝ → E × E}
variable (g : Good j A ε D L B H)
include g

theorem error (hw : ‖w‖ ≤ R) (hsize : size B H D L R ≤ 1/100)
    (small : ‖j.offset w 0‖ ≤ 1/1000)
    (hz : Solves (errorField j.toJet A) (j.offset w 0) z) {t : ℝ} (ht : t ∈ window) :
    ‖(z t - j.offset w t).1‖ ≤ cost ε D L B H R / 30 ∧
    ‖z t - j.offset w t‖ ≤ 4 * cost ε D L B H R / 15 := by
  let u := fun s ↦ z s - j.offset w s
  let a := fun s ↦ A ((j.center s).1 + (z s).1) - j.accel s - j.offsetAccel w s
  have hd : ∀ s ∈ window, HasDerivWithinAt u ((u s).2, a s) window s :=
    fun s hs ↦ (hz.2 s hs).sub (g.offset_deriv w hs)
  have init : ‖u 0‖ ≤ 0 := by simp only [u,hz.1,sub_self,norm_zero,le_refl]
  have hg := g.cost_nonneg ((norm_nonneg w).trans hw)
  have ha (s : ℝ) (hs : s ∈ window) : ‖a s‖ ≤ 2*‖(u s).1‖ + cost ε D L B H R := by
    have hc := hz.enclosed small g.linearTest.errorSize hs
    have hq := g.linearTest.forceLip s hs _ ((fstNorm _).trans hc) _
      ((g.offset_size hw hs).trans hsize)
    have he : a s = (A ((j.center s).1 + (z s).1) - A ((j.center s).1 + (j.offset w s).1)) +
        (A ((j.center s).1 + (j.offset w s).1) - j.accel s - j.offsetAccel w s) := by
      unfold a
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hq (g.residual hw hsize hs))
  obtain ⟨p,v⟩ := pairBound hd init hg ha ht
  change ‖(u t).1‖ ≤ _ ∧ max ‖(u t).1‖ ‖(u t).2‖ ≤ _
  exact ⟨by linarith only [p],max_le (by linarith only [p,hg]) (by linarith only [v])⟩

theorem position (hw : ‖w‖ ≤ R) (hsize : size B H D L R ≤ 1/100)
    (small : ‖j.offset w 0‖ ≤ 1/1000)
    (hz : Solves (errorField j.toJet A) (j.offset w 0) z) {t : ℝ} (ht : t ∈ window) :
    ‖(z t).1‖ ≤ size B H D L R + cost ε D L B H R / 30 := by
  have he := (g.error hw hsize small hz ht).1
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he (g.offset_size hw ht))

end Trial.Good
end SJSUQuadratic
end
