/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Tracks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Full configuration residuals for the proposed center. The pair
acceleration is stored with its ordered displacement in both orientations. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis

@[expose] def gravity (x : Track) (p : Family) (t : ℝ) : Configuration 2 :=
  fun i ↦ actual (p.sun i).w 160 t • atTime x 160 t i

@[expose] def interaction (x : Track) (p : Family) (t : ℝ) : Mutual 2 :=
  fun i k ↦ actual (p.pair i k).w 160 t • (atTime x 160 t i - atTime x 160 t k)

@[expose] def gravityI (x : Track) (p : Family) (a : Fin 2) (i : Fin 3) :=
  pack (p.sun i).w * coded x i a

@[expose] def interactionI (x : Track) (p : Family) (a : Fin 2) (i k : Fin 3) :=
  pack (p.pair i k).w * (coded x i a - coded x k a)

@[expose] def centerProbe (x : Track) (p : Family) (m : Masses) (i : Fin 3) (a : Fin 2) :=
  state (coded (speed (speed x)) i a)
    (combination m i (gravityI x p a) (interactionI x p a i))

variable {x : Track} {p : Family} {k : ℤ} {m : Masses} {t : ℝ}

theorem center_entry (hg : OnGrid x 74 165) (hp : EdgeProbes x k p)
    (hm : ∀ i, (m i).natAbs ≤ 2^160) (i : Fin 3) (a : Fin 2)
    (test : centerProbe x p m i a = true) (ht : t ∈ window) :
    |assemble (mass m) (gravity x p t) (interaction x p t) i a -
      atTime (speed (speed x)) 160 t i a| ≤ planarTolerance.center := by
  have hh : Code (fun r ↦ -assemble (mass m) (gravity x p r) (interaction x p r) i a)
      (combination m i (gravityI x p a) (interactionI x p a i)) 146 480
      (6*(2^342*2^160)) := by
    apply assembled hm
    · exact fun j ↦ ((Code.checked_num 160 (hp.sun j).w).mul
        ((point_segment hg j).pos a)).cap (by decide +kernel)
    exact fun j ne ↦ ((Code.checked_num 160 (hp.pair i j ne).w).mul
      ((point_pair hg i j).pos a)).cap (by decide +kernel)
  have hc := ((Code.checked_dd (n := 72) 160 (hg i a)).promote 320).add hh
  have he := hc.error (by decide +kernel) 120 (by decide) (by decide +kernel) test (window_abs ht)
  exact (sub_bound he).trans (by norm_num [planarTolerance])

theorem config_bound {f : Configuration 2} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i a, |f i a| ≤ r) : ‖f‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro a
  rw [Real.norm_eq_abs]
  exact h i a

theorem center_pass (hg : OnGrid x 74 165) (hp : EdgeProbes x k p)
    (hm : ∀ i, (m i).natAbs ≤ 2^160) (test : ∀ i a, centerProbe x p m i a = true)
    {q : PathData 2} (hx : q.center = arc x 160)
    (ha : q.accel = atTime (speed (speed x)) 160) (ht : t ∈ window) :
    ‖approximateForce (family x p) (mass m) q t - q.accel t‖ ≤ planarTolerance.center := by
  unfold approximateForce relative nominal
  rw [hx,ha]
  exact config_bound (by norm_num [planarTolerance])
    fun i a ↦ center_entry hg hp hm i a (test i a) ht

end SJSUPacked
end
