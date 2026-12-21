/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Interior bounds on the first and second variations. Both follow from
double integration, with the inhomogeneous term of the second equation
bounded using the first equation.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extra acceleration data represent half of the Hessian. -/
structure Trial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] extends Jet E where
  bend : ℝ → Quad (E × E)
  curveAccel : ℝ → E × E → E
  quadratic : ℝ → Quad E

namespace Trial

@[expose] def slope (B D : ℝ) := 4*B/3+D/30
@[expose] def curve (B H D L : ℝ) := 4*H/3+(L+slope B D ^ 2)/30

structure Good (j : Trial E) (A : E → E) (ε D L B H : ℝ) : Prop where
  linearTest : Valid j.toJet A ε D 1 B
  Lpos : 0 ≤ L
  initial : Bounded (j.bend 0) H
  second : ∀ t ∈ window, Bounded (j.quadratic t) 1
  cubic : ∀ t ∈ window, ∀ u, ‖u‖ ≤ 1/100 →
    ‖A ((j.center t).1 + u) - j.accel t - j.linear t u - j.quadratic t u u‖ ≤ ε+2*‖u‖^3
  derivative : ∀ t ∈ window, ∀ w,
    HasDerivWithinAt (fun s ↦ j.bend s w w)
      ((j.bend t w w).2,j.curveAccel t w) window t
  defect : ∀ t ∈ window, ∀ w,
    ‖j.linear t (j.bend t w w).1 + j.quadratic t (j.frame t w).1 (j.frame t w).1 -
      j.curveAccel t w‖ ≤ L*‖w‖^2

theorem pairBound {z : ℝ → E × E} {a : ℝ → E} {r b : ℝ}
    (hd : ∀ t ∈ window, HasDerivWithinAt z ((z t).2,a t) window t)
    (h0 : ‖z 0‖ ≤ r) (hb : 0 ≤ b)
    (ha : ∀ t ∈ window, ‖a t‖ ≤ 2*‖(z t).1‖ + b) {t : ℝ} (ht : t ∈ window) :
    ‖(z t).1‖ ≤ 4*r/3 + b/30 ∧ ‖(z t).2‖ ≤ 5*r/3 + 4*b/15 := by
  apply secondOrderBound (z := fun s ↦ (z s).1) (v := fun s ↦ (z s).2) (a := a)
    _ _ ((fstNorm _).trans h0) ((sndNorm _).trans h0) hb ha t ht
  · intro s hs
    exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
  · intro s hs
    exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)

namespace Good
variable {j : Trial E} {A : E → E} {ε D L B H R : ℝ} {w : E × E}
variable (g : Good j A ε D L B H)
include g

theorem positive : 0 ≤ slope B D ∧ 0 ≤ curve B H D L := by
  have hb := g.linearTest.B_nonneg
  have hd := g.linearTest.D_nonneg
  have hh := g.initial.nonneg
  have hl := g.Lpos
  unfold curve slope
  constructor <;> positivity

theorem first_at (hw : ‖w‖ ≤ R) {t : ℝ} (ht : t ∈ window) :
    ‖(j.frame t w).1‖ ≤ slope B D * R := by
  have d := g.linearTest
  have h0 := (d.frameInitial w).trans (mul_le_mul_of_nonneg_left hw d.B_nonneg)
  have he (s : ℝ) (hs : s ∈ window) :
      ‖j.frameAccel s w‖ ≤ 2 * ‖(j.frame s w).1‖ + D*R := by
    have hh := (d.variation s hs w).trans (mul_le_mul_of_nonneg_left hw d.D_nonneg)
    rw [norm_sub_rev] at hh
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add hh (d.operator s hs _)).trans ?_)
    exact le_of_eq (add_comm _ _)
  have hn := mul_nonneg d.D_nonneg ((norm_nonneg w).trans hw)
  have hp := pairBound (z := fun s ↦ j.frame s w) (a := fun s ↦ j.frameAccel s w)
    (fun s hs ↦ d.frameDeriv s hs w) h0 hn he ht
  exact hp.1.trans (le_of_eq (by unfold slope; ring))

theorem second_at (hw : ‖w‖ ≤ R) {t : ℝ} (ht : t ∈ window) :
    ‖(j.bend t w w).1‖ ≤ curve B H D L * R^2 := by
  let b := L*R^2+(slope B D*R)^2
  have he (s : ℝ) (hs : s ∈ window) : ‖j.curveAccel s w‖ ≤ 2*‖(j.bend s w w).1‖+b := by
    have hd := (g.defect s hs w).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) g.Lpos)
    rw [norm_sub_rev] at hd
    have ht' := (g.second s hs).diag (g.first_at hw hs)
    rw [one_mul] at ht'
    have ho := g.linearTest.operator s hs (j.bend s w w).1
    have hsum := (norm_add_le _ _).trans (add_le_add ho ht')
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add hd hsum).trans ?_)
    exact le_of_eq (by unfold b; ring)
  have hl := g.Lpos
  have hn : 0 ≤ b := by unfold b; positivity
  have hp := pairBound (z := fun s ↦ j.bend s w w) (a := fun s ↦ j.curveAccel s w)
    (fun s hs ↦ g.derivative s hs w) (g.initial.diag hw) hn he ht
  exact hp.1.trans (le_of_eq (by unfold curve b; ring))

end Good
end Trial
end SJSUQuadratic
end
