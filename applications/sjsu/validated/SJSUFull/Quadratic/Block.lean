/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Use a common upper bound for the radius on a whole block. The radius
charged at each step is the linear interpolation of the two ends of
the block. The scalar checks use only the table supplied here.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite

structure Block where
  steps : ℕ
  B : ℚ
  C : ℚ
  H : ℚ
  stop : ℚ

namespace Block
open Scalar
variable {a : Block} {x y : Node} {r : ℚ} {i : ℕ}

@[expose] def inc (a : Block) (r : ℚ) := (a.stop-r)/a.steps
@[expose] def point (a : Block) (r : ℚ) (i : ℕ) := r+i*a.inc r
@[expose] def factor (a : Block) := a.C*(2*a.H*a.stop)

@[expose] def ready (a : Block) (r : ℚ) : Bool :=
  decide (0 < a.steps ∧ 0 ≤ r ∧ r ≤ a.stop ∧
    a.B*a.stop + a.H*a.stop^2 ≤ 1/10^7 ∧
    a.factor < 1 ∧ a.C*jump a.B a.H a.stop ≤ (1-a.factor)*a.inc r ∧
    size a.B a.H a.stop+cost a.B a.H a.stop/30 ≤ 1/100)

structure Valid (a : Block) (r : ℚ) : Prop where
  positive : 0 < a.steps
  nonnegative : 0 ≤ r
  increase : r ≤ a.stop
  displacement : a.B*a.stop + a.H*a.stop^2 ≤ 1/10^7
  contraction : a.factor < 1
  increment : a.C*jump a.B a.H a.stop ≤ (1-a.factor)*a.inc r
  distance : size a.B a.H a.stop+cost a.B a.H a.stop/30 ≤ 1/100

theorem valid (h : a.ready r = true) : a.Valid r := by
  obtain ⟨p,q,m,d,f,c,t⟩ := of_decide_eq_true h
  exact ⟨p,q,m,d,f,c,t⟩

@[expose] def fits (a : Block) (x : Node) := x.B ≤ a.B ∧ x.C ≤ a.C ∧ x.H ≤ a.H

@[expose] def safe (x : Node) (r : ℚ) := x.B*r + x.H*r^2 ≤ 1/10^7

theorem point_zero (a : Block) (r : ℚ) : a.point r 0 = r := by simp [point]

namespace Valid
variable (h : a.Valid r)
include h

theorem end_eq : a.point r a.steps = a.stop := by
  have hn : (a.steps:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.positive.ne'
  rw [point,inc,mul_div_cancel₀ _ hn,add_sub_cancel]

theorem nonneg : 0 ≤ a.inc r :=
  div_nonneg (sub_nonneg.mpr h.increase) (Nat.cast_nonneg _)

theorem mono {j : ℕ} (hj : i ≤ j) : a.point r i ≤ a.point r j :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) h.nonneg)

theorem range (hi : i ≤ a.steps) : 0 ≤ a.point r i ∧ a.point r i ≤ a.stop := by
  refine ⟨?_,(h.mono hi).trans_eq h.end_eq⟩
  exact h.nonnegative.trans ((a.point_zero r).symm.trans_le (h.mono (Nat.zero_le i)))

theorem vertex (hx : x.Test) (f : a.fits x) (hi : i ≤ a.steps) :
    safe x (a.point r i) := by
  have hB : 0 ≤ x.B := by unfold Node.B; positivity
  have h₀ := (h.range hi).1
  have h₁ := (h.range hi).2
  exact (add_le_add (mul_le_mul f.1 h₁ h₀ (hB.trans f.1))
    (mul_le_mul f.2.2 (pow_le_pow_left₀ h₀ h₁ _) (sq_nonneg _)
      (hx.nonneg.trans f.2.2))).trans h.displacement

end Valid
end Block
end SJSUQuadratic.Finite
end
