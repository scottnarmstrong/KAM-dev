/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.PreviousJet
import Mathlib.Tactic.FinCases

/-! The integer tests for the first interval, reduced in the kernel. -/
public section
namespace SJSUPacked.Previous

theorem boundaries : Connections data.x data.y beginning terminal := by
  constructor
  · unfold Meet
    decide +kernel
  · intro ⟨r,j,k⟩
    fin_cases r <;> fin_cases j <;> fin_cases k <;> unfold Meet <;> decide +kernel

theorem towardsSun : ∀ i, AuxTests (coded data.x i) (coded (speed data.x) i)
    (startI data.x i) solarI true (data.p.sun i) := by
  intro i
  fin_cases i <;> constructor
  all_goals decide +kernel

theorem betweenBodies : ∀ i k, i ≠ k → AuxTests (coded data.x i-coded data.x k)
    (coded (speed data.x) i-coded (speed data.x) k) (startI data.x i-startI data.x k)
    solarI false (data.p.pair i k) := by
  intro i k ne
  fin_cases i <;> fin_cases k
  all_goals first | exact False.elim (ne rfl) | constructor
  all_goals decide +kernel

theorem stateChecks : ∀ i a, centerProbe data.x data.p massesI i a = true := by
  decide +kernel

theorem transport : ∀ j i a, columnProbe (data.y j) data.p massesI i a = true := by
  intro ⟨r,j,k⟩
  fin_cases r <;> fin_cases j <;> fin_cases k <;> decide +kernel

theorem step : StepTest data beginning terminal :=
  ⟨boundaries,⟨towardsSun,betweenBodies⟩,stateChecks,transport⟩

end SJSUPacked.Previous
