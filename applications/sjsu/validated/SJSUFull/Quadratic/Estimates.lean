/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Arithmetic.SumEstimates

/-!
Numerical bounds for one way of producing the polynomial data.
The inequalities concern rational numbers. The link to the arithmetic
and coefficient guards in an external computation is a separate argument.
-/

public section
namespace SJSUQuadratic.Estimates
open SJSUEstimates

@[expose] def cut : Rat := small 54

/-- Error in one component of the identity for the cubic tensor of
the radial potential. Use 35 coefficients, numbered from 0 to 34. -/
@[expose] def tensor : Rat :=
  (small 64+35*20000*v)/(1-h)+
    (2*35*1024*8+8*73*4*64+5*43*8*64)*tail 35

/-- Replace the rounded square by the polynomial sum of squares and
clear the last denominator with the Jacobian identity. -/
@[expose] def clear : Rat :=
  1366*(tensor+22*squareError 2)+5*(jacobianIdentity+17*squareError 2)*86

@[expose] def budget (n k : Nat) (a : Rat) : Rat :=
  if n < k then a*cut else 27*small 24

/-- Error relative to the product of the supplied polynomials.
Errors in approximating the true Hessian enter a different test. -/
@[expose] def inner : Rat :=
  sumFirst (fun n => (cut+2*(n+1)*budget n 13 33)*h^n) 25+2*35*8*16*tail 25

@[expose] def outer : Rat :=
  sumFirst (fun n => (cut+2*(n+1)*budget n 11 17)*h^n) 25+2*25*8*16*tail 25+44*inner

@[expose] def linear : Rat :=
  sumFirst (fun n => (small 40+6*(n+1)*budget n 11 17)*h^n) 25+
    6*43*8*16*tail 25+132*256*v

theorem sufficient :
    1024/(1-h)+squareError 2 ≤ 1366 ∧ 8/(1-h) ≤ 11 ∧ 16/(1-h) ≤ 22 ∧
    64/(1-h) ≤ 86 ∧ 4*22^2*11 ≤ 10^5 ∧
    4*22^2*(15*86^2+9*1366)*86 ≤ 10^13 ∧
    4*22^2*clear ≤ 2/10^8 ∧
    2*outer+55*cut+linear ≤ 3/10^9 := by
  decide +kernel

end SJSUQuadratic.Estimates
