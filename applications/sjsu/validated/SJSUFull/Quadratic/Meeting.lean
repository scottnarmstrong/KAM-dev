/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Error
import Mathlib.Tactic.Linarith

/-!
Entering the next quadratic chart. A comparison uses a trial radius R
on the entire step, so the same scalar increment may also cover a block.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Meeting (j : Trial E) (b c : Chart E) (U V W : ℝ) : Prop where
  basic : Joins j.toJet b.toVertex c.toVertex U V
  initial : b.bend = j.bend 0
  final : ∀ w, ‖j.bend (1/4) w w - c.bend w w‖ ≤ W*‖w‖^2
  nonneg : 0 ≤ W

@[expose] def mismatch (ε D L B H U V W R : ℝ) :=
  4*Trial.cost ε D L B H R/15 + U + V*R + W*R^2

/-- B,H are bounds at the current vertex. C,H' refer to the next vertex. -/
structure Allowance (ε D L B H C H' U V W r s R : ℝ) : Prop where
  small : B*r+H*r^2 ≤ 1/1000
  monotone : r ≤ s
  cap : s ≤ R
  size : Trial.size B H D L R ≤ 1/100
  contraction : Chart.factor C H' R < 1
  increment : C*mismatch ε D L B H U V W R ≤ (1-Chart.factor C H' R)*(s-r)

namespace Meeting
variable {j : Trial E} {b c : Chart E} {U V W : ℝ} {w x₀ : E × E}
variable {A : E → E} {x : ℝ → E × E} {ε D L B H B' C H' r s R : ℝ}
variable (m : Meeting j b c U V W)
include m

theorem atStart (hx : x₀ - b.center = b.frame w + b.bend w w) :
    x₀ - j.center 0 = j.offset w 0 := by
  unfold Trial.offset
  rw [← m.initial]
  change x₀ - j.toJet.center 0 = j.toJet.frame 0 w + b.bend w w
  rw [← m.basic.initial,← m.basic.start]
  exact hx

theorem atEnd (hw : ‖w‖ ≤ R)
    (ht : ‖x₀-j.center (1/4)-j.offset w (1/4)‖ ≤ 4*Trial.cost ε D L B H R/15) :
    ‖x₀-c.center-c.frame w-c.bend w w‖ ≤ mismatch ε D L B H U V W R := by
  have hf := (m.basic.frame w).trans (mul_le_mul_of_nonneg_left hw m.basic.V_nonneg)
  have hk := (m.final w).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw 2) m.nonneg)
  have he : x₀-c.center-c.frame w-c.bend w w =
      (x₀-j.center (1/4)-j.offset w (1/4)) + (j.center (1/4)-c.center) +
      (j.frame (1/4) w-c.frame w) + (j.bend (1/4) w w-c.bend w w) := by
    unfold Trial.offset
    abel
  rw [he]
  have h₁ := (norm_add_le _ _).trans (add_le_add ht m.basic.center)
  have h₂ := (norm_add_le _ _).trans (add_le_add h₁ hf)
  exact (norm_add_le _ _).trans (add_le_add h₂ hk)

theorem advance [CompleteSpace E] [FiniteDimensional ℝ E]
    (h : j.Good A ε D L B H) (hc : c.Good B' C H')
    (hs : Allowance ε D L B H C H' U V W r s R) (hi : b.Inside x₀ r)
    (hx : Solves (field A) x₀ x) : c.Inside (x (1/4)) s := by
  obtain ⟨w,hw,h₀⟩ := hi
  have hr := hw.trans (hs.monotone.trans hs.cap)
  have hz := h.linearTest.displacement hx
  rw [m.atStart h₀] at hz
  have ht := (h.linearTest.frameInitial w).trans
    (mul_le_mul_of_nonneg_left hw h.linearTest.B_nonneg)
  have hb : ‖j.offset w 0‖ ≤ 1/1000 :=
    (norm_add_le _ _).trans ((add_le_add ht (h.initial.diag hw)).trans hs.small)
  have hh := (h.error hr hs.size hb hz SJSUAnalysis.atEnd).2
  have cap : r+(s-r) ≤ R := by rw [add_sub_cancel]; exact hs.cap
  have ha := hc.advance hw (sub_nonneg.mpr hs.monotone) cap hs.contraction hs.increment
    (m.atEnd hr hh)
  rwa [add_sub_cancel] at ha

end Meeting
end SJSUQuadratic
end
