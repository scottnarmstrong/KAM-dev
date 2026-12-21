/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.NoCrossing
public import SJSUFull.Quadratic.Application
import Mathlib.Tactic.NormNum

/-!
Project Kepler elements and direct distances on the larger canonical
box. The interval may end at any of the indicated horizons. The local
tests are still required over the full million years in both directions.
-/

public section
noncomputable section
namespace SJSULP
open SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel
open SJSUQuadratic.Planar

theorem quadraticNoCrossing (h : Validated) {z : Phase 2} (hz : Cube z (1/10^17))
    {years : ℝ} (ht : years ∈ Set.Icc (0:ℝ) 1000000) : NoCrossing z (l*years) := by
  have hh := mul_le_mul_of_nonneg_left ht.2 scaling.time.le
  apply noCrossing (fullCanonical h (hz.bound (by norm_num))) _ hh
  rw [mul_neg]
  exact neg_le_neg hh

theorem thousand (h : Validated) {z : Phase 2} (hz : Cube z (1/10^17)) :
    NoCrossing z (l*1000) :=
  quadraticNoCrossing h hz (by norm_num [Set.mem_Icc])

theorem million (h : Validated) {z : Phase 2} (hz : Cube z (1/10^17)) :
    NoCrossing z (l*1000000) :=
  quadraticNoCrossing h hz (by norm_num [Set.mem_Icc])

end SJSULP
end
