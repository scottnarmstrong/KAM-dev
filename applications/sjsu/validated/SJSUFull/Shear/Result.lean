/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Local
public import SJSUFull.Shear.Planar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A bound uniform over candidate frames. Only elementary estimates on the
physical motion, one-step accuracy on the scaling columns and the stated
scalar recurrence enter the final implication.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis SJSUAnalysis.Orbital SJSUBasis.Radius Set

variable {d T : ℕ} {κ ρ : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d}
variable {P : Projection d} {p : Trial} {δ : ℕ → ℝ}

theorem output (frame : Frame P p T) (good : Accurate κ c x P δ T)
    {i j : ℕ} (hi : i ≤ 4*T) (hj : j ≤ 4*T) (start : Window (x (time j))) :
    ‖response x (time j) (time i)‖ ≤ gain P p i j * 42 := by
  have he := stability (column κ c x P j) δ good.size good.positive (good.step j hj) hj hi
  have hb := frame.recover i hi (tangent κ c x (time j) (time i))
  have hz : ‖column κ c x P j j‖ ≤ ‖P j‖ * 42 := by
    rw [column,tangent_at]
    exact ((P j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left start.initialBound (norm_nonneg _))
  calc
    _ ≤ ‖tangent κ c x (time j) (time i)‖ := norm_fst_le _
    _ ≤ p.b i * ‖column κ c x P j i‖ := hb
    _ ≤ p.b i * ((101/100) * (‖P j‖ * 42)) :=
      mul_le_mul_of_nonneg_left (he.trans
        (mul_le_mul_of_nonneg_left hz (by norm_num))) (frame.b i hi).1
    _ = _ := by unfold gain; ring

theorem local_growth (frame : Frame P p T) (good : Accurate κ c x P δ T)
    (w : ∀ t ∈ Icc (0:ℝ) T, Window (x t)) : Growth (gain P p) T := by
  intro i hi j hj long
  have upper := output frame good hi hj (w _ (time_mem hj))
  have lower := (w _ (time_mem hi)).responseBound (time j)
  have he : |time i-time j| = |(i:ℝ)-j|/4 := by
    rw [time,time,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith

theorem bound (ht : 2000 ≤ T) (w : ∀ t ∈ Icc (0:ℝ) T, Window (x t))
    (frame : Frame P p T) (good : Accurate κ c x P δ T)
    (r : Recurrence p T ρ) : ρ < 400/(T:ℝ)^3 := by
  have hp := (w _ (time_mem (Nat.zero_le (4*T)))).fast
  have hz : 0 < ‖x (time 0)‖ :=
    lt_of_lt_of_le (by linarith : 0 < ‖(x (time 0)).2‖) (norm_snd_le _)
  exact limitation ht (frame.progress ht r hz) frame.fits (local_growth frame good w)

variable {y : ℝ → State 2} {Q : Projection 2}

theorem planar (ht : 2000 ≤ T) (motion : Motion κ c y 0 T) (bands : InBands κ c y 0 T)
    (frame : Frame Q p T) (good : Accurate κ c y Q δ T)
    (r : Recurrence p T ρ) : ρ < 400/(T:ℝ)^3 :=
  bound ht (window motion bands) frame good r

theorem million (motion : Motion κ c y 0 1000000) (bands : InBands κ c y 0 1000000)
    (frame : Frame Q p 1000000) (good : Accurate κ c y Q δ 1000000)
    (r : Recurrence p 1000000 ρ) : ρ < 4/10^16 := by
  have h := planar (by decide : 2000 ≤ 1000000) motion bands frame good r
  norm_num at h ⊢
  linarith

theorem billion (motion : Motion κ c y 0 1000000000) (bands : InBands κ c y 0 1000000000)
    (frame : Frame Q p 1000000000) (good : Accurate κ c y Q δ 1000000000)
    (r : Recurrence p 1000000000 ρ) : ρ < 4/10^25 := by
  have h := planar (by decide : 2000 ≤ 1000000000) motion bands frame good r
  norm_num at h ⊢
  linarith

end SJSUShear
end
