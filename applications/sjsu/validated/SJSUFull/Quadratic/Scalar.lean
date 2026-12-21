/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Node
import Mathlib.Tactic.NormNum

/-!
Scalar tests on the radii, written over the rationals. A whole block
can use a common cap R and a fresh radius at each step.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite

namespace Scalar

@[expose] def slope (b : ℚ) := 4*b/3+(2/10^16)/30

@[expose] def bend (b h : ℚ) := 4*h/3+(1/10^6+slope b^2)/30

@[expose] def size (b h R : ℚ) := slope b*R + bend b h*R^2

@[expose] def cost (b h R : ℚ) :=
  2/10^32+(2/10^16)*R+(1/10^6)*R^2+2*slope b*bend b h*R^3+(bend b h)^2*R^4+
    2*(size b h R)^3

@[expose] def jump (b h R : ℚ) :=
  4*cost b h R/15 + 2/2^160 + (24/2^96)*R + (288/2^54)*R^2

@[expose] def rate (a : Node) (R : ℚ) := a.C*(2*a.H*R)

structure Test (a b : Node) (r s R : ℚ) : Prop where
  small : a.B*r+a.H*r^2 ≤ 1/1000
  monotone : r ≤ s
  cap : s ≤ R
  step : size a.B a.H R ≤ 1/100
  contraction : rate b R < 1
  increment : b.C*jump a.B a.H R ≤ (1-rate b R)*(s-r)
  distance : size a.B a.H R+cost a.B a.H R/30 ≤ 1/100

theorem cast_size (b h R : ℚ) :
    (size b h R : ℝ) = Trial.size b h (2/10^16) (1/10^6) R := by
  simp only [size,slope,bend,Trial.size,Trial.slope,Trial.curve,Rat.cast_add,Rat.cast_mul,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]

theorem cast_cost (b h R : ℚ) :
    (cost b h R : ℝ) = Trial.cost (2/10^32) (2/10^16) (1/10^6) b h R := by
  simp only [cost,cast_size,slope,bend,Trial.cost,Trial.slope,Trial.curve,
    Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]

theorem cast_jump (b h R : ℚ) :
    (jump b h R : ℝ) = mismatch (2/10^32) (2/10^16) (1/10^6) b h
      (2/2^160) (24/2^96) (288/2^54) R := by
  simp only [jump,cast_cost,mismatch,Rat.cast_add,Rat.cast_mul,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]

theorem cast_rate (a : Node) (R : ℚ) :
    (rate a R : ℝ) = Chart.factor a.C a.H R := by
  simp only [rate,Chart.factor,Rat.cast_mul,Rat.cast_ofNat]

theorem Test.sound {a b : Node} {r s R : ℚ} (h : Test a b r s R) :
    Allowance (2/10^32) (2/10^16) (1/10^6) a.B a.H b.C b.H
      (2/2^160) (24/2^96) (288/2^54) r s R := by
  refine ⟨?_,Rat.cast_le.mpr h.monotone,Rat.cast_le.mpr h.cap,?_,?_,?_⟩
  · simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
      Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h.small
  · simpa only [cast_size,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).mpr h.step
  · simpa only [cast_rate,Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr h.contraction
  simpa only [cast_jump,cast_rate,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    using (Rat.cast_le (K := ℝ)).mpr h.increment

end Scalar
end SJSUQuadratic.Finite
end
