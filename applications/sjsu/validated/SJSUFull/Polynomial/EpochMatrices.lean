/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.EpochJet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Kernel checks of both frame inverses and the epoch. -/
public section
noncomputable section
namespace SJSUPacked.Epoch
open SJSUAnalysis SJSUAnalysis.PlanarModel

theorem initialState : readPoint beginning.z 160 = stored := by
  apply Prod.ext
  all_goals funext i a
  all_goals fin_cases i <;> fin_cases a <;>
    norm_num [readPoint,beginning,beginningZ,stored,twelve,six,Orbital.three]

theorem startMatrix : AtVertex beginning := by
  refine ⟨beginningP,?_⟩
  constructor
  all_goals decide +kernel

theorem endMatrix : AtVertex terminal := by
  refine ⟨terminalP,?_⟩
  constructor
  all_goals decide +kernel

end SJSUPacked.Epoch
end
