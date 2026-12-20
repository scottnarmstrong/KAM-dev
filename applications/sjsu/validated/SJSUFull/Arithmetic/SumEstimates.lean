/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Arithmetic.Estimates

/-! Sufficient rational bounds for the second integer route. These checks
start from the arithmetic inequalities in the note, not from machine code. -/
public section
namespace SJSUEstimates

/-- Each quantity is a weighted coefficient sum, per single scalar entry.
The variation test contains the dyadic masses and unrounded application
of the proposed Jacobian. The Jacobian test uses the exact square. -/
theorem sumBounds :
    squareError 2 ≤ 15/10^38 ∧
    radialError ≤ 2/10^34 ∧
    jacobianIdentity + 17*squareError 2 ≤ 2/10^19 ∧
    stateError 2 - 172*weightError 2 ≤ 5/10^34 ∧
    frameLow 6 + 6*43*8^2*tail 43 + 6*11*256*v ≤ 9/10^18 := by
  decide +kernel

/-- One-sided bounds after narrowing, in units of 2^-96. These cover
either two or three components per body. -/
theorem narrowed :
    3*(2*32+1+2) ≤ 205 ∧ 3*(2*4+1+2) ≤ 33 ∧
    2*(32+4+1+2) ≤ 78 ∧ 3*(129*78+2) ≤ 31000 ∧
    3*64^2+3*2*v ≤ 12289 := by decide +kernel

/-- The extra residual checks for the recorded observations, at the exact
nominal dyadic vertices. The same inequalities cover exact mass parameters. -/
theorem observations :
    small 70 + (2050+205)*v < 1/10^20 ∧
    small 70 + (100+2)*v < 1/10^20 ∧
    41*2*v + 49/10^20 + 33*v < 1/10^15 ∧
    41*(2+2*12289)*v + 12289/10^20 + 31000*v < 1/10^15 := by decide +kernel

/-- A residual on F rounded to 60 places in base two implies the required
residual on the exact integer frame. The first bound is taken from the logs. -/
theorem fullInverse :
    (1:Rat)/10^8 + 12*11000000*small 60 < small 12 := by decide +kernel

end SJSUEstimates
