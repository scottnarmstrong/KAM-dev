/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.RevisitJet
import Mathlib.Tactic.FinCases

/-!
The stored mixed-precision W on the Jupiter–Uranus edge at year 57,500
fails one sufficient per-coefficient bound. We check the failure and
the alternative test on precisely the same polynomials.
-/
public section
namespace SJSUPacked.Revisit
open SumTest

theorem maskFails : bound
    (2*square (coded data.x 0-coded data.x 2)*pack (derivative w4) +
     3*squareP (coded data.x 0-coded data.x 2)
       (coded (speed data.x) 0-coded (speed data.x) 2)*pack w4) 219 (480-122) = false := by
  decide +kernel

theorem radiusJU : RadiusTest (coded data.x 0-coded data.x 2) s4 w4 solarI false := by
  constructor
  all_goals try unfold algebraic
  all_goals decide +kernel

theorem towardSun : ∀ i, EdgeSum (coded data.x i) (sq.sun i) solarI true (data.p.sun i) := by
  intro i
  fin_cases i <;> constructor
  all_goals try apply RadiusTest.mk
  all_goals try unfold algebraic
  all_goals decide +kernel

theorem betweenBodies : ∀ i k, i ≠ k → EdgeSum (coded data.x i-coded data.x k)
    (sq.pair i k) solarI false (data.p.pair i k) := by
  intro i k ne
  fin_cases i <;> fin_cases k
  all_goals first | exact False.elim (ne rfl) | constructor
  all_goals try apply RadiusTest.mk
  all_goals try unfold algebraic
  all_goals decide +kernel

theorem stateChecks : ∀ i a, positionSum data.x data.p massesI i a = true := by
  decide +kernel

theorem transported : ∀ j i a, tangentSum (data.y j) data.p massesI i a = true := by
  intro ⟨r,j,k⟩
  fin_cases r <;> fin_cases j <;> fin_cases k <;> decide +kernel

theorem boundaries : Connections data.x data.y beginning terminal := by
  constructor
  · unfold Meet
    decide +kernel
  · intro ⟨r,j,k⟩
    fin_cases r <;> fin_cases j <;> fin_cases k <;> unfold Meet <;> decide +kernel

theorem verified : EitherStep data beginning terminal :=
  ⟨boundaries, Or.inr ⟨sq, boundaries.center.grid,fun i ↦ (boundaries.frame i).grid,
    ⟨towardSun,betweenBodies⟩,stateChecks,transported⟩⟩

end SJSUPacked.Revisit
