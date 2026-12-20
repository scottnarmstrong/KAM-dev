/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Step
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Enclosing the physical displacement and the defect in a transported frame.
All norms at the state level are product norms, hence maxima.
-/

public section
noncomputable section
namespace SJSUAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Position estimate up to the end of one step. -/
@[expose] def ell (B ε r : ℝ) : ℝ := 4 * (B*r) / 3 + ε / 30

/-- Acceleration error after subtracting the first variation. -/
@[expose] def forcing (B ε D Q r : ℝ) : ℝ := ε + D * r + Q * ell B ε r ^ 2

private theorem pairBound {z : ℝ → E × E} {a : ℝ → E} {r b : ℝ}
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

namespace Valid
variable {j : Jet E} {A : E → E} {ε D Q B r : ℝ} {w : E × E}
variable {z : ℝ → E × E}
variable (h : Valid j A ε D Q B)
include h

theorem smallStart (hwr : ‖w‖ ≤ r) (hbr : B*r ≤ 1/1000) :
    ‖j.frame 0 w‖ ≤ 1/1000 :=
  (h.frameInitial w).trans ((mul_le_mul_of_nonneg_left hwr h.B_nonneg).trans hbr)

theorem position (hwr : ‖w‖ ≤ r) (hbr : B*r ≤ 1/1000)
    (hz : Solves (errorField j A) (j.frame 0 w) z) {t : ℝ} (ht : t ∈ window) :
    ‖(z t).1‖ ≤ ell B ε r := by
  have init : ‖z 0‖ ≤ B*r :=
    hz.1.symm ▸ (h.frameInitial w).trans (mul_le_mul_of_nonneg_left hwr h.B_nonneg)
  have size {t : ℝ} (ht : t ∈ window) := hz.enclosed (h.smallStart hwr hbr) h.errorSize ht
  exact (pairBound (z := z) (a := fun s ↦ A ((j.center s).1 + (z s).1) - j.accel s)
    hz.2 init h.ε_nonneg
    (fun s hs ↦ h.accelSize _ hs _ ((fstNorm _).trans (size hs))) ht).1

private theorem projectedAccel (s : ℝ) (hs : s ∈ window) (u : E)
    (hu : ‖u‖ ≤ 1/100) (hu' : ‖u‖ ≤ ell B ε r) (hw : ‖w‖ ≤ r) :
    ‖A ((j.center s).1 + u) - j.accel s - j.frameAccel s w‖ ≤
      2 * ‖u - (j.frame s w).1‖ + forcing B ε D Q r := by
  let c := (j.center s).1
  let y := (j.frame s w).1
  have e1 := h.operator s hs (u-y)
  have e2 := h.residual s hs
  have e3 := (h.variation s hs w).trans (mul_le_mul_of_nonneg_left hw h.D_nonneg)
  have e4 := (h.expansion s hs u hu).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu' 2) h.Q_nonneg)
  have de : A (c+u) - j.accel s - j.frameAccel s w =
      j.linear s (u-y) + ((A c - j.accel s) + (j.linear s y - j.frameAccel s w) +
        (A (c+u) - A c - j.linear s u)) := by
    rw [map_sub]
    abel
  rw [de]
  exact (norm_add_le _ _).trans (add_le_add e1
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add e2 e3)) e4)))

/-- The subtracted linear variation has zero position and velocity error at
the start. Its uniform error through the full step is the acceleration
forcing times 4/15. -/
theorem transported (hwr : ‖w‖ ≤ r) (hbr : B*r ≤ 1/1000)
    (hz : Solves (errorField j A) (j.frame 0 w) z) {t : ℝ} (ht : t ∈ window) :
    ‖z t - j.frame t w‖ ≤ 4 * forcing B ε D Q r / 15 := by
  let u := fun s ↦ z s - j.frame s w
  let a := fun s ↦ A ((j.center s).1 + (z s).1) - j.accel s - j.frameAccel s w
  have hd : ∀ s ∈ window, HasDerivWithinAt u ((u s).2, a s) window s := by
    intro s hs
    exact (hz.2 s hs).sub (h.frameDeriv s hs w)
  have init : ‖u 0‖ ≤ 0 := by simp only [u, hz.1, sub_self, norm_zero, le_refl]
  have size {t : ℝ} (ht : t ∈ window) := hz.enclosed (h.smallStart hwr hbr) h.errorSize ht
  have hg : 0 ≤ forcing B ε D Q r :=
    add_nonneg (add_nonneg h.ε_nonneg
      (mul_nonneg h.D_nonneg ((norm_nonneg w).trans hwr))) (mul_nonneg h.Q_nonneg (sq_nonneg _))
  have ha (s : ℝ) (hs : s ∈ window) : ‖a s‖ ≤ 2 * ‖(u s).1‖ + forcing B ε D Q r :=
    h.projectedAccel _ hs _ ((fstNorm _).trans (size hs)) (h.position hwr hbr hz hs) hwr
  obtain ⟨p,v⟩ := pairBound hd init hg ha ht
  change max ‖(u t).1‖ ‖(u t).2‖ ≤ _
  exact max_le (by linarith only [p, hg]) (by linarith only [v])

end Valid
end SJSUAnalysis
end
