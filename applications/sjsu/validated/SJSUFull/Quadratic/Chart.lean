/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Contract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Quadratic charts at a vertex. The correction in linear coordinates is
bounded using the inverse norm. The initial hypothesis may instead give
a sharper bound on that particular linear coordinate.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] extends Vertex E where
  bend : Quad (E × E)

namespace Chart
variable {v : Chart E} {r H B C : ℝ} {w x : E × E}

@[expose] def Inside (v : Chart E) (x : E × E) (r : ℝ) :=
  ∃ w, ‖w‖ ≤ r ∧ x - v.center = v.frame w + v.bend w w

structure Good (v : Chart E) (B C H : ℝ) : Prop where
  basis : Controlled v.toVertex B C
  bound : Bounded v.bend H

theorem Good.enclose (h : Good v B C H) (hi : v.Inside x r) :
    ‖x-v.center‖ ≤ B*r + H*r^2 := by
  obtain ⟨z,hz,hx⟩ := hi
  rw [hx]
  exact (norm_add_le _ _).trans (add_le_add
    ((h.basis.bound _).trans (mul_le_mul_of_nonneg_left hz h.basis.B_nonneg))
    (h.bound.diag hz))

variable [FiniteDimensional ℝ E]

private theorem inverse (h : Controlled v.toVertex B C) :
    ∃ P : E × E → E × E, (∀ a, v.frame (P a) = a) ∧ (∀ b, P (v.frame b) = b) ∧
      ∀ a b, ‖P a - P b‖ ≤ C*‖a-b‖ := by
  choose P hP hn using h.solve
  have sur : Function.Surjective v.frame.toLinearMap := fun a => ⟨P a,hP a⟩
  have inj : Function.Injective v.frame := LinearMap.injective_iff_surjective.mpr sur
  refine ⟨P,hP,fun b => inj (hP _),?_⟩
  intro a b
  have he : P a - P b = P (a-b) := by
    apply inj
    rw [map_sub,hP,hP,hP]
  rw [he]
  exact hn _

variable [CompleteSpace E] {R d : ℝ}

@[expose] def factor (C H R : ℝ) := C*(2*H*R)

private theorem attain (h : Good v B C H) (hd : 0 ≤ d)
    (hR : ‖w‖ + d ≤ R) (hk : factor C H R < 1)
    (hm : ∀ P : E × E → E × E, (∀ b, P (v.frame b) = b) →
      (∀ a b, ‖P a - P b‖ ≤ C*‖a-b‖) →
      ∀ u, ‖u-w‖ ≤ d → ‖P (x-v.center-v.bend u u)-w‖ ≤ d) :
    ∃ u, ‖u-w‖ ≤ d ∧ x-v.center = v.frame u + v.bend u u := by
  obtain ⟨P,hP,hL,hN⟩ := inverse h.basis
  have hC := h.basis.C_nonneg
  have hH := h.bound.nonneg
  have hR' : 0 ≤ R := (add_nonneg (norm_nonneg w) hd).trans hR
  have inside (u : E × E) (hu : ‖u-w‖ ≤ d) : ‖u‖ ≤ R := by
    rw [add_comm] at hR
    exact (norm_le_norm_sub_add u w).trans ((add_le_add_left hu _).trans hR)
  let G := fun u ↦ P (x-v.center-v.bend u u)
  have hl (u : E × E) (hu : ‖u-w‖ ≤ d) (a : E × E) (ha : ‖a-w‖ ≤ d) :
      ‖G u-G a‖ ≤ factor C H R*‖u-a‖ := by
    refine (hN _ _).trans ?_
    have he : x-v.center-v.bend u u-(x-v.center-v.bend a a) = -(v.bend u u-v.bend a a) :=
      by abel
    rw [he,norm_neg,factor,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound.diff (inside _ hu) (inside _ ha)) hC
  have hpos : 0 ≤ factor C H R := by unfold factor; positivity
  obtain ⟨u,hu,he⟩ := contract (G := G) hd hpos hk (hm P hL hN) hl
  have hv : v.frame u = x-v.center-v.bend u u := (congrArg v.frame he.symm).trans (hP _)
  exact ⟨u, hu, by rw [hv,sub_add_cancel]⟩

/-- Start from a bound on the actual linear coordinates of the initial state. -/
theorem Good.start (h : Good v B C H) {a : ℝ} (hr : 0 ≤ r)
    (hi : SJSUAnalysis.Inside v.toVertex x a) (hk : factor C H r < 1)
    (ha : a + C*(H*r^2) ≤ r) : v.Inside x r := by
  obtain ⟨z,hz,hx⟩ := hi
  have maps (P : E × E → E × E) (hL : ∀ b, P (v.frame b) = b)
      (hN : ∀ a b, ‖P a - P b‖ ≤ C*‖a-b‖) (u : E × E) (hu : ‖u-0‖ ≤ r) :
      ‖P (x-v.center-v.bend u u)-0‖ ≤ r := by
    rw [sub_zero] at hu ⊢
    have ep : P (x-v.center) = z := by rw [show x-v.center = v.frame z from hx,hL]
    have hn := hN (x-v.center-v.bend u u) (x-v.center)
    rw [show x-v.center-v.bend u u-(x-v.center) = -v.bend u u by abel,
      norm_neg,ep] at hn
    have hb := hn.trans (mul_le_mul_of_nonneg_left (h.bound.diag hu) h.basis.C_nonneg)
    refine (norm_le_norm_sub_add _ z).trans ?_
    exact (add_le_add hb hz).trans (by rwa [add_comm])
  obtain ⟨u,hu,he⟩ := attain (x := x) (w := 0) h hr (by simp) hk maps
  exact ⟨u,by simpa only [sub_zero] using hu,he⟩

/-- Only the increment d pays for the nonlinear inversion. -/
theorem Good.advance (h : Good v B C H) {e : ℝ}
    (hw : ‖w‖ ≤ r) (hd : 0 ≤ d) (hR : r+d ≤ R)
    (hk : factor C H R < 1) (hm : C*e ≤ (1-factor C H R)*d)
    (hx : ‖x-v.center-v.frame w-v.bend w w‖ ≤ e) : v.Inside x (r+d) := by
  have hwr := (add_le_add_left hw d).trans hR
  have maps (P : E × E → E × E) (hL : ∀ b, P (v.frame b) = b)
      (hN : ∀ a b, ‖P a - P b‖ ≤ C*‖a-b‖) (u : E × E) (hu : ‖u-w‖ ≤ d) :
      ‖P (x-v.center-v.bend u u)-w‖ ≤ d := by
    have hu' : ‖u‖ ≤ R := (norm_le_norm_sub_add u w).trans
      ((add_le_add_left hu _).trans (by rwa [add_comm]))
    have hw' : ‖w‖ ≤ R := (le_add_of_nonneg_right hd).trans hwr
    have hc := (h.bound.diff hu' hw').trans (mul_le_mul_of_nonneg_left hu
      (mul_nonneg (mul_nonneg (by norm_num) h.bound.nonneg) ((norm_nonneg w).trans hw')))
    have hsub := hN (x-v.center-v.bend u u) (v.frame w)
    have he : x-v.center-v.bend u u-v.frame w =
        x-v.center-v.frame w-v.bend w w - (v.bend u u-v.bend w w) := by abel
    rw [hL, he] at hsub
    have hd' := (norm_sub_le _ _).trans (add_le_add hx hc)
    refine (hsub.trans (mul_le_mul_of_nonneg_left hd' h.basis.C_nonneg)).trans ?_
    unfold factor at hm
    linarith only [hm]
  obtain ⟨u,hu,he⟩ := attain h hd hwr hk maps
  refine ⟨u,(norm_le_norm_sub_add u w).trans ?_,he⟩
  exact (add_le_add hu hw).trans (le_of_eq (add_comm _ _))

end Chart
end SJSUQuadratic
end
