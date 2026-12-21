/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Slope
public import SJSUFull.Analysis.Join
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Variation error on one quarter year. The true linearization is taken at
the exact solution. The proposed linearization is taken at the polynomial.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E → E} {L : ℝ → E →L[ℝ] E} {j : Jet E}
variable {x y : ℝ → E × E} {ε D B r : ℝ}

private theorem estimate {z : ℝ → E × E} {a : ℝ → E} {b : ℝ}
    (hd : ∀ t ∈ window, HasDerivWithinAt z ((z t).2, a t) window t)
    (h0 : ‖z 0‖ ≤ r) (hb : 0 ≤ b)
    (ha : ∀ t ∈ window, ‖a t‖ ≤ 2*‖(z t).1‖ + b) {t : ℝ} (ht : t ∈ window) :
    ‖(z t).1‖ ≤ 4*r/3 + b/30 ∧ ‖(z t).2‖ ≤ 5*r/3 + 4*b/15 := by
  apply secondOrderBound (z := fun s ↦ (z s).1) (v := fun s ↦ (z s).2) (a := a)
    _ _ ((fstNorm _).trans h0) ((sndNorm _).trans h0) hb ha t ht
  · intro s hs
    exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
  · intro s hs
    exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)

structure Linear (A : E → E) (x y : ℝ → E × E) (L : ℝ → E →L[ℝ] E) : Prop where
  deriv : ∀ t ∈ window, HasDerivWithinAt y ((y t).2,L t (y t).1) window t
  bound : ∀ t ∈ window, ∀ z, ‖L t z‖ ≤ 2*‖z‖
  expand : ∀ t ∈ window, Expansion A (x t).1 (L t)

variable {w : E × E}

theorem Linear.position (h : Linear A x y L) (init : ‖y 0‖ ≤ 6*‖w‖)
    {t : ℝ} (ht : t ∈ window) : ‖(y t).1‖ ≤ 8*‖w‖ := by
  have ha (u : ℝ) (hu : u ∈ window) :
      ‖L u (y u).1‖ ≤ 2*‖(y u).1‖ + 0 := by simpa using h.bound u hu (y u).1
  have hp := estimate (a := fun u ↦ L u (y u).1) h.deriv init le_rfl ha ht
  linarith [hp.1]

theorem Linear.forcing (h : Linear A x y L) (test : Valid j A ε D 1 B)
    (hr : 0 < r) (ht : 2*r ≤ 1/100) (y0 : ‖y 0‖ ≤ 6*‖w‖)
    {t : ℝ} (hmem : t ∈ window) (hx : ‖(x t).1-(j.center t).1‖ ≤ r) :
    ‖L t (y t).1 - j.frameAccel t w‖ ≤
      2 * ‖(y t).1 - (j.frame t w).1‖ + (D+48*r)*‖w‖ := by
  have hj : Expansion A (j.center t).1 (j.linear t) := by
    intro u hu
    simpa only [one_mul] using test.expansion t hmem u hu
  have hs := (hj.slope (h.expand t hmem) hr ht hx (y t).1).trans
    (mul_le_mul_of_nonneg_left (h.position y0 hmem) (by positivity))
  have he : L t (y t).1 - j.frameAccel t w =
      j.linear t ((y t).1 - (j.frame t w).1) +
        ((L t (y t).1 - j.linear t (y t).1) +
          (j.linear t (j.frame t w).1 - j.frameAccel t w)) := by
    rw [map_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add (test.operator t hmem _)
  exact (norm_add_le _ _).trans (by linarith [test.variation t hmem w])

theorem Linear.compare (h : Linear A x y L) (test : Valid j A ε D 1 B)
    (hr : 0 < r) (ht : 2*r ≤ 1/100) (hb : B ≤ 6) (hi : y 0 = j.frame 0 w)
    (hx : ∀ t ∈ window, ‖(x t).1 - (j.center t).1‖ ≤ r) :
    ‖y (1/4) - j.frame (1/4) w‖ ≤ 4*(D+48*r)/15 * ‖w‖ := by
  have hn : ‖y 0‖ ≤ 6*‖w‖ := by
    rw [hi]
    exact (test.frameInitial w).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  let z := fun t ↦ y t - j.frame t w
  let a := fun t ↦ L t (y t).1 - j.frameAccel t w
  have hd : ∀ t ∈ window, HasDerivWithinAt z ((z t).2,a t) window t :=
    fun t hu ↦ (h.deriv t hu).sub (test.frameDeriv t hu w)
  have hz : ‖z 0‖ ≤ 0 := by simp [z,hi]
  have hc : 0 ≤ (D+48*r)*‖w‖ := by have := test.D_nonneg; positivity
  obtain ⟨pq,pv⟩ := estimate hd hz hc
    (fun t hu ↦ h.forcing test hr ht hn hu (hx t hu)) atEnd
  change max ‖(z (1/4)).1‖ ‖(z (1/4)).2‖ ≤ _
  exact max_le (by linarith) (by linarith)

end SJSUShear
end
