/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.EpochMatrices
public import SJSUFull.Polynomial.EpochStep
import Mathlib.Tactic.NormNum

/-! A closed initial-value theorem for one quarter-year of the planar system. -/
public section
noncomputable section
namespace SJSUPacked.Epoch
open SJSUAnalysis SJSUAnalysis.PlanarModel

@[expose] def vertices (i : ℕ) := readCorner (ends beginning terminal i)

theorem epochEnclosure {x₀ : Phase} (hx : ‖x₀-center‖ ≤ 1/10^22) :
    ForwardEnclosed (l^2) c x₀ (1/4) 1 vertices :=
  quarterYear step startMatrix endMatrix initialState hx

theorem exactOrbit : ForwardEnclosed (l^2) c center (1/4) 1 vertices :=
  epochEnclosure (by rw [sub_self,norm_zero]; norm_num)

end SJSUPacked.Epoch
end
