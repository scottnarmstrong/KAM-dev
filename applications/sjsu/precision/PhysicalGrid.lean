/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.InitialValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# How the physical SJSU input box compares with a dyadic grid

This is about the epoch only. In the interval from -32 to -16 the
binary64 lattice has spacing 2^(-48) in AU. No assertion about a
floating-point implementation is needed in the proof.
-/
public section
noncomputable section
namespace SJSUAnalysis.PlanarModel
open Orbital Canonical

theorem position_accuracy {u v : State 2} {r : ℝ} (h : ‖u-v‖ ≤ r) :
    |u.1 2 0 - v.1 2 0| ≤ r := by
  have a : ‖u.1 - v.1‖ ≤ r := (le_max_left _ _).trans h
  have b : ‖u.1 2 - v.1 2‖ ≤ r := (norm_le_pi_norm (u.1-v.1) 2).trans a
  exact (Real.norm_eq_abs _).ge.trans ((norm_le_pi_norm (u.1 2-v.1 2) 0).trans b)

theorem uranus_interval :
    11045/10^19 < center.1 2 0 - (-5142042541877986)/2^48 ∧
    center.1 2 0 - (-5142042541877986)/2^48 < 11046/10^19 := by
  have e := abs_le.mp (position_accuracy initial)
  norm_num [stored,three] at e ⊢
  constructor <;> linarith only [e.1,e.2]

theorem grid_gap (n : ℤ) :
    11045/10^19 < |(n:ℝ)/2^48 - center.1 2 0| := by
  rcases le_or_gt n (-5142042541877986) with lo | hi
  · have l : (n:ℝ) ≤ -5142042541877986 := by exact_mod_cast lo
    exact lt_of_lt_of_le (by linarith only [l,uranus_interval.1]) (neg_le_abs _)
  · have r : (-5142042541877985:ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt hi
    exact lt_of_lt_of_le (by linarith only [r,uranus_interval.2]) (le_abs_self _)

theorem excludes_grid (x : State 2) (box : ‖x-center‖ ≤ 1/10^15) (n : ℤ) :
    x.1 2 0 ≠ (n:ℝ)/2^48 := by
  intro eq
  have c := position_accuracy box
  rw [eq] at c
  linarith only [c,grid_gap n]

#print axioms uranus_interval
#print axioms grid_gap
#print axioms excludes_grid

end SJSUAnalysis.PlanarModel
end
end
