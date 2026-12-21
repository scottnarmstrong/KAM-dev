/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Mesh
public import SJSUFull.Shear.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Numerical comparison for a subinterval of at most one tenth of the
original duration. The same increasing sequence works in either direction.
Here s = 1/T and T is the length of the original interval in years.
-/

public section
noncomputable section
namespace SJSUShift
open SJSUAnalysis SJSUShear Set

@[expose] def physical (s : ℝ) := s^3/5000
@[expose] def initial (s : ℝ) := 245*s^2/10^5
@[expose] def ramp (s : ℝ) (i : ℕ) := 25*s^2/10^4 + 35*i*s^3/10^4
@[expose] def limit (T : ℕ) := 12*(T:ℝ)

structure Range (T n : ℕ) (s ε D U V : ℝ) : Prop where
  scale : Scale T s
  precision : Precision s ε D U V
  long : 1000000 ≤ T
  span : 5*n ≤ 2*T

variable {T n i : ℕ} {s ε D U V : ℝ}

namespace Range
variable (h : Range T n s ε D U V)
include h

theorem tiny : s^2 ≤ 1/10^12 := by
  have t : (1000000:ℝ) ≤ T := by exact_mod_cast h.long
  have hu := mul_le_mul_of_nonneg_right t h.scale.pos.le
  rw [h.scale.unit] at hu
  nlinarith only [hu,h.scale.pos]

theorem limit_mul : limit T * s = 12 := by
  unfold limit
  linarith only [h.scale.unit]

theorem inverse : limit T * V ≤ 1/101 := by
  have k := mul_le_mul_of_nonneg_left h.precision.frames.2
    (by unfold limit; positivity : 0 ≤ limit T)
  linarith only [k,congrArg (fun x : ℝ ↦ x*s) h.limit_mul,h.scale.small]

theorem frame : V ≤ 1/100 := by
  linarith only [h.precision.frames.2,h.tiny]

theorem size (hi : i ≤ n) : ramp s i ∈ Icc 0 (4*s^2/1000) := by
  have hs := h.scale.pos
  have hi' : 5*(i:ℝ) ≤ 2*T := by
    exact_mod_cast (Nat.mul_le_mul_left 5 hi).trans h.span
  unfold ramp
  refine ⟨by positivity,?_⟩
  have u := mul_le_mul_of_nonneg_right hi' (show 0 ≤ s^3 by positivity)
  have v := congrArg (fun x : ℝ ↦ x*s^2) h.scale.unit
  linarith only [u,v,sq_nonneg s]

theorem vertex (hi : i ≤ n) : wide * ramp s i + U ≤ 1/10^12 := by
  unfold wide
  linarith only [(h.size hi).2,h.precision.positions.2,h.scale.pow.1,h.tiny]

theorem small (hi : i < n) : wide * ramp s i ≤ 1/1000 := by
  linarith only [h.vertex hi.le,h.precision.positions.1]

theorem start :
    initial s + factor (limit T)*(U+V*initial s) ≤ ramp s 0 := by
  have g : U+V*initial s ≤ s^4/10^8 := by
    have d := mul_le_mul_of_nonneg_right h.precision.frames.2
      (show 0 ≤ initial s by unfold initial; positivity)
    unfold initial at d ⊢
    linarith only [d,h.precision.positions.2,show 0 ≤ s^4 by positivity]
  have k := mul_le_mul_of_nonneg_left g
    (show 0 ≤ limit T by unfold limit; positivity)
  have hh := congrArg (fun x : ℝ ↦ x*s^3) h.limit_mul
  have h3 := mul_le_mul_of_nonneg_right h.scale.small (sq_nonneg s)
  unfold initial at k
  unfold factor initial ramp
  push_cast
  linarith only [k,hh,h3,sq_nonneg s]

theorem inside (hi : i ≤ 4*T) :
    radius s i + limit T * physical s ≤ initial s := by
  unfold physical initial
  have hh := congrArg (fun x : ℝ ↦ x*s^2) h.limit_mul
  linarith only [hh,(h.scale.radii hi).2,sq_nonneg s]

end Range
end SJSUShift
end
