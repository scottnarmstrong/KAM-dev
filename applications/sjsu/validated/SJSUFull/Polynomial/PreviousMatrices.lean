/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.PreviousJet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Kernel checks of both frame inverses and the epoch. -/
public section
noncomputable section
namespace SJSUPacked.Previous
open SJSUAnalysis SJSUAnalysis.PlanarModel

theorem initialState : readPoint beginning.z 160 = SJSUAnalysis.flip stored := by
  apply Prod.ext
  all_goals funext i a
  all_goals fin_cases i <;> fin_cases a <;>
    norm_num [readPoint,beginning,beginningZ,SJSUAnalysis.flip,stored,twelve,six,Orbital.three]

theorem startMatrix : AtVertex beginning := by
  refine ⟨beginningP,?_⟩
  constructor
  all_goals decide +kernel

theorem endMatrix : AtVertex terminal := by
  refine ⟨terminalP,?_⟩
  constructor
  all_goals decide +kernel

end SJSUPacked.Previous
end
