/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.TenGyr.Edges
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Center and frame bounds for each coordinate of the equations. -/

public section
noncomputable section
namespace SJSUPacked.TenGyr
open Set SJSUAnalysis SJSUAnalysis.Edge
open SJSUPacked.SumTest (Squares first)

@[expose] def gravity (x : Track) (p : Family) (t : ℝ) : Configuration 2 :=
  fun i ↦ actual (p.sun i).w 192 t • atTime x 160 t i

@[expose] def interaction (x : Track) (p : Family) (t : ℝ) : Mutual 2 :=
  fun i k ↦ actual (p.pair i k).w 192 t • (atTime x 160 t i - atTime x 160 t k)

@[expose] def positionSum (x : Track) (p : Family) (m : Masses) (i : Fin 3) (a : Fin 2) :=
  weighted (coded (speed (speed x)) i a*2^352 +
    combination m i (gravityI x p a) (interactionI x p a i)) 158 512 1 (10^46)

@[expose] def tangentSum (y : Track) (p : Family) (m : Masses) (i : Fin 3) (a : Fin 2) :=
  weighted (coded (speed (speed y)) i a*2^256 +
    combination m i (tangentI y p a) (mutualI y p a i)) 94 352 1 (10^24)

variable {x y : Track} {p : Family} {k : ℤ} {m : Masses} {t : ℝ} {b : Squares}

theorem center_entry (hg : OnGrid x 80 165) (hp : EdgeSums x k b p)
    (hm : ∀ i, (m i).natAbs ≤ 2^160) (i : Fin 3) (a : Fin 2)
    (test : positionSum x p m i a = true) (ht : t ∈ window) :
    |assemble (mass m) (gravity x p t) (interaction x p t) i a -
      atTime (speed (speed x)) 160 t i a| ≤ tenGyrTolerance.center := by
  have hh : Code (fun r ↦ -assemble (mass m) (gravity x p r) (interaction x p r) i a)
      (combination m i (gravityI x p a) (interactionI x p a i)) 158 512
      (6*(2^374*2^160)) := by
    apply assembled hm
    · exact fun j ↦ ((Code.checked_num 192 (hp.sun j).radial.weight).mul
        ((Ten.point_segment hg j).pos a)).cap (by decide +kernel)
    exact fun j ne ↦ ((Code.checked_num 192 (hp.pair i j ne).radial.weight).mul
      ((Ten.point_pair hg i j).pos a)).cap (by decide +kernel)
  have hc := ((Code.checked_dd (n := 78) 160 (hg i a)).promote 352).add hh
  have he := hc.total_error (by decide +kernel) (by decide +kernel) test (window_abs ht)
  exact (sub_bound he).trans (by norm_num [tenGyrTolerance])

theorem center_pass (hg : OnGrid x 80 165) (hp : EdgeSums x k b p)
    (hm : ∀ i, (m i).natAbs ≤ 2^160) (test : ∀ i a, positionSum x p m i a = true)
    {q : PathData 2} (hx : q.center = arc x 160)
    (ha : q.accel = atTime (speed (speed x)) 160) (ht : t ∈ window) :
    ‖approximateForce (edges b p) (mass m) q t - q.accel t‖ ≤ tenGyrTolerance.center := by
  unfold approximateForce relative nominal
  rw [hx,ha]
  exact config_bound (by norm_num [tenGyrTolerance])
    fun i a ↦ center_entry hg hp hm i a (test i a) ht

theorem column_entry (hy : OnGrid y 48 99) (hp : EdgeSums x k b p)
    (hm : ∀ i, (m i).natAbs ≤ 2^160) (i : Fin 3) (a : Fin 2)
    (test : tangentSum y p m i a = true) (ht : t ∈ window) :
    |approximateTangent (edges b p) (mass m) t (atTime y 96 t) i a -
      atTime (speed (speed y)) 96 t i a| ≤ 1/10^24 := by
  let f (r : ℝ) : Configuration 2 := fun l ↦ action (p.sun l).j r (atTime y 96 r l)
  let g (r : ℝ) : Mutual 2 :=
    fun l j ↦ action (p.pair l j).j r (atTime y 96 r l - atTime y 96 r j)
  have hh : Code (fun r ↦ -assemble (mass m) (f r) (g r) i a)
      (combination m i (tangentI y p a) (mutualI y p a i)) 94 352
      (6*(2^212*2^160)) := by
    apply assembled hm
    · intro l
      apply Ten.action_code (z := point y 96 l) (d := coded y l) (hp.sun l).grid
      exact fun b ↦ (Code.checked_num 96 (hy l b)).cap (by decide +kernel)
    intro l ne
    apply Ten.action_code (z := pairPoint y 96 i l) (d := coded y i - coded y l)
      (hp.pair i l ne).grid
    exact fun b ↦ ((Code.checked_num 96 (hy i b)).sub
      (Code.checked_num 96 (hy l b))).cap (by decide +kernel)
  have hc := ((Code.checked_dd (n := 46) 96 (hy i a)).promote 256).add hh
  have he := hc.total_error (by decide +kernel) (by decide +kernel) test (window_abs ht)
  exact (sub_bound he).trans (by norm_num)

theorem column_pass (hy : OnGrid y 48 99) (hp : EdgeSums x k b p)
    (hm : ∀ i, (m i).natAbs ≤ 2^160) (test : ∀ i a, tangentSum y p m i a = true)
    (ht : t ∈ window) : ‖approximateTangent (edges b p) (mass m) t (atTime y 96 t) -
      atTime (speed (speed y)) 96 t‖ ≤ 1/10^24 :=
  config_bound (by norm_num) fun i a ↦ column_entry hy hp hm i a (test i a) ht

end SJSUPacked.TenGyr
end
