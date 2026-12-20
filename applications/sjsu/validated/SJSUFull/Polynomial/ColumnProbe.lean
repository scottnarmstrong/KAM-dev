/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.CenterProbe
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The integer probes for one column of the variation equation. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis

@[expose] def actionI (j : TwoMatrix) (a : Fin 2) (z : Line) :=
  pack (j a 0) * z 0 + pack (j a 1) * z 1
@[expose] def tangentI (y : Track) (p : Family) (a : Fin 2) (i : Fin 3) :=
  actionI (p.sun i).j a (coded y i)
@[expose] def mutualI (y : Track) (p : Family) (a : Fin 2) (i k : Fin 3) :=
  actionI (p.pair i k).j a (coded y i - coded y k)
@[expose] def columnProbe (y : Track) (p : Family) (m : Masses) (i : Fin 3) (a : Fin 2) :=
  variation (coded (speed (speed y)) i a)
    (combination m i (tangentI y p a) (mutualI y p a i))

variable {x y : Track} {p : Family} {k : ℤ} {m : Masses} {t : ℝ}

theorem checked_geom {xs : List ℤ} {n b : ℕ} (h : checked xs n b = true) :
    within (2^b) 1 xs := by
  rw [checked,Bool.and_eq_true] at h
  have hh := h.2
  clear h
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hh
    rw [within,Nat.mul_one]
    exact ⟨hh.1,ih hh.2⟩

theorem position_col (hy : OnGrid y 44 99) (ht : t ∈ window) :
    ‖atTime y 96 t‖ ≤ 11 := by
  apply config_bound (by norm_num)
  intro i a
  have hh := geometric (checked_geom (hy i a)) (window_abs ht)
  rw [atTime,actual,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^96)]
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  norm_num

theorem action_code {j : TwoMatrix} {z : Plane} {d : Line}
    (hj : ∀ a b, checked (j a b) 42 99 = true)
    (hy : ∀ b, Code (fun r ↦ z r b) (d b) 44 96 (2^106)) (a : Fin 2) :
    Code (fun r ↦ action j r (z r) a) (actionI j a d) 86 192 (2^212) := by
  have h₀ := (Code.checked_num 96 (hj a 0)).mul (hy 0)
  have h₁ := (Code.checked_num 96 (hj a 1)).mul (hy 1)
  exact (h₀.add h₁).cap (by decide +kernel)

theorem column_entry (hy : OnGrid y 44 99) (hp : EdgeProbes x k p)
    (hm : ∀ i, (m i).natAbs ≤ 2^160) (i : Fin 3) (a : Fin 2)
    (test : columnProbe y p m i a = true) (ht : t ∈ window) :
    |approximateTangent (family x p) (mass m) t (atTime y 96 t) i a -
      atTime (speed (speed y)) 96 t i a| ≤ 87/2^64 := by
  let f (r : ℝ) : Configuration 2 := fun l ↦ action (p.sun l).j r (atTime y 96 r l)
  let g (r : ℝ) : Mutual 2 :=
    fun l j ↦ action (p.pair l j).j r (atTime y 96 r l - atTime y 96 r j)
  have hh : Code (fun r ↦ -assemble (mass m) (f r) (g r) i a)
      (combination m i (tangentI y p a) (mutualI y p a i)) 86 352
      (6*(2^212*2^160)) := by
    apply assembled hm
    · intro l
      apply action_code (z := point y 96 l) (d := coded y l) (hp.sun l).j
      exact fun b ↦ (Code.checked_num 96 (hy l b)).cap (by decide +kernel)
    intro l ne
    apply action_code (z := pairPoint y 96 i l) (d := coded y i - coded y l) (hp.pair i l ne).j
    exact fun b ↦ ((Code.checked_num 96 (hy i b)).sub
      (Code.checked_num 96 (hy l b))).cap (by decide +kernel)
  have hc := ((Code.checked_dd (n := 42) 96 (hy i a)).promote 256).add hh
  have he := hc.error (by decide +kernel) 64 (by decide) (by decide +kernel) test (window_abs ht)
  exact (sub_bound he).trans (by norm_num)

theorem column_pass (hy : OnGrid y 44 99) (hp : EdgeProbes x k p)
    (hm : ∀ i, (m i).natAbs ≤ 2^160) (test : ∀ i a, columnProbe y p m i a = true)
    (ht : t ∈ window) : ‖approximateTangent (family x p) (mass m) t (atTime y 96 t) -
      atTime (speed (speed y)) 96 t‖ ≤ 87/2^64 :=
  config_bound (by norm_num) fun i a ↦ column_entry hy hp hm i a (test i a) ht

end SJSUPacked
end
