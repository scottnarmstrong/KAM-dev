/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Interpolate
public import SJSUFull.Basis.Route
public import SJSUFull.Basis.TenForward
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Insert the planar acceleration bounds and the recorded grid bounds.
The analytic inputs for this comparison are explicit hypotheses.
-/

public section
noncomputable section
namespace SJSUBasis.TenForward

@[expose] def solar : ℝ := 485784/100000
@[expose] def separation : ℝ := 306284/100000

@[expose] def rate : ℝ :=
  3*40*((1003/1000)/solar^3 + (4/1000)/separation^3) +
  (62/10)*6*40*((1003/1000)/solar^4 + (8/1000)/separation^4)

@[expose] def frame : ℝ := 219412628/100000000
@[expose] def inverse : ℝ := 8850695943543391/100000000

variable {ι κ : Type*} {A : ι → ℝ → ℝ} {D : κ → ℝ → ℝ} {M N : ℝ}
  {U : Vec 12 → Vec 12} {B C : ℝ}

theorem continuous (ha : Profile A frame rate M) (hd : Profile D inverse rate N) :
    M*N < 206532536 := by
  have hr : 0 ≤ rate ∧ rate < 128 := by norm_num [rate,solar,separation]
  have h := ha.upper hr.1 hr.2
  have k := hd.upper hr.1 hr.2
  apply lt_of_le_of_lt (mul_le_mul h k hd.nonnegative (ha.nonnegative.trans h))
  norm_num [frame,inverse,rate,solar,separation]

theorem comparison (ha : Profile A frame rate M) (hd : Profile D inverse rate N)
    (hu : Between data U) (hf : Factors U B C) : M*N < (1319/1000)*(B*C) := by
  have h := universal (hu.transport (checked passes).q) hf
  linarith [continuous ha hd]

/-- Compare the two suprema M and N of the fitted frame and its inverse with
any other family carried by the same map between the selected times.
In the intended application A and D range over signed coordinate evaluations
on each quarter-year interval and on inputs in the unit ball. -/
theorem all_bases {τ : Type*} {s t : τ} {Y V : τ → Vec 12 → Vec 12}
    (ha : Profile A frame rate M) (hd : Profile D inverse rate N)
    (hu : Between data U)
    (hy : ∀ i, Operator (Y i) B) (hv : ∀ i, Operator (V i) C)
    (hi : ∀ x, Y s (V s x) = x) (hf : ∀ x, U (Y s x) = Y t x) :
    M*N < (1319/1000)*(B*C) :=
  comparison ha hd hu (carried hy hv hi hf)

end SJSUBasis.TenForward
end
