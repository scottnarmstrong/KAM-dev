/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Giga.Charges
public import SJSUFull.Quadratic.Meeting

/-!
Scalar comparisons for long integrations in a quadratic chart. A block
contains 10,000 quarter years. The last join in each block is allowed
larger errors in the position, velocity and first variation. Second
variation errors are charged at every join. No orbit data enter this file.
-/

public section
noncomputable section
namespace SJSUQuadratic.Long
open SJSUAnalysis SJSUReplay Finset

/-- B bounds the frame, C its inverse, H the quadratic map at a vertex,
L the defect in its differential equation, W the mismatch at a join.
The coordinate radius grows from r to at most R. The physical radius is ρ. -/
structure Design where
  plan : Giga.Plan
  B : ℝ
  C : ℝ
  H : ℝ
  L : ℝ
  W : ℝ
  r : ℝ
  R : ℝ
  ρ : ℝ

namespace Design

@[expose] def ε := (3/10^42 : ℝ)
@[expose] def D := (8/10^22 : ℝ)

variable (d : Design)
@[expose] def rate := Chart.factor d.C d.H d.R
@[expose] def price (u v : ℝ) :=
  d.C * mismatch ε D d.L d.B d.H u v d.W d.R / (1-d.rate)
@[expose] def ordinary := d.price (2*(1/2^160)) (24/2^96)
@[expose] def restart := d.price (2*(1/2^160)+1/2^130) (24/2^96+12/2^62)
@[expose] def charge (i : ℕ) := d.price (Giga.U i) (Giga.V i)
@[expose] def radius (n : ℕ) := d.r + ∑ i ∈ range n, d.charge i
@[expose] def total :=
  d.plan.ticks*d.ordinary + (↑(d.plan.ticks/10000 : ℕ) : ℝ)*(d.restart-d.ordinary)

structure Fits : Prop where
  inverse : InvertibleTest d.plan.peak (1/2^12) (18/2^60) d.C
  frame : 0 ≤ d.B
  bound : 0 ≤ d.C
  bend : 0 ≤ d.H
  defect : 0 ≤ d.L
  join : 0 ≤ d.W
  physical : 0 ≤ d.ρ
  positive : 0 ≤ d.r
  ordered : d.r ≤ d.R
  small : d.B*d.R+d.H*d.R^2 ≤ 1/10^7
  size : Trial.size d.B d.H D d.L d.R ≤ 1/100
  position : Trial.size d.B d.H D d.L d.R + Trial.cost ε D d.L d.B d.H d.R/30 ≤ 1/100
  contraction : d.rate < 1
  initial : d.C*(d.ρ+1/2^160) + d.C*(d.H*d.r^2) ≤ d.r
  sum : d.total ≤ d.R-d.r

end Design
end SJSUQuadratic.Long
end
