/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Run the scalar comparison again on the same polynomial data for a small
central neighborhood. This tighter bound controls the derivative error.
-/

public section
noncomputable section
namespace SJSUShear
open Set SJSUAnalysis

variable {T i : ℕ} {s ε D U V b c : ℝ}

theorem Scale.increase (h : Scale T s) (hi : i < 4*T)
    (hb : b ∈ Icc (0:ℝ) 6) (hc : c ∈ Icc (0:ℝ) (12*T))
    (e : Precision s ε D U V) :
    radius s i + delta b c ε D 1 U V (radius s i) ≤ radius s (i+1) := by
  have hr := h.radii hi.le
  have h1 := mul_le_mul e.linear.2 hr.2 hr.1 (by positivity)
  have h2 := mul_le_mul e.frames.2 hr.2 hr.1 (by positivity)
  have hz : 0 ≤ ell b ε (radius s i) := by
    have := hb.1
    have := e.state.1
    have := hr.1
    unfold ell
    positivity
  have h3 := pow_le_pow_left₀ hz (h.width hi.le hb.2 e) 2
  unfold allowance at h3
  have h4 : 4 * forcing b ε D 1 (radius s i) / 15 + U + V * radius s i ≤ s^4/12/10^7 := by
    unfold forcing
    linarith only [e.state.2,e.positions.2,h1,h2,h3,sq_nonneg (s^2)]
  have h5 := mul_le_mul_of_nonneg_left h4 hc.1
  have h6 := mul_le_mul_of_nonneg_right (h.cap hc.2)
    (by have := h.pos; positivity : 0 ≤ s^3)
  unfold delta
  rw [show radius s (i+1) = radius s i + s^3/10^7 by unfold radius; push_cast; ring]
  linarith only [h5,h6]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E → E} {v : ℕ → Vertex E} {j : ℕ → Jet E}
variable {B C r : ℕ → ℝ} {x : ℝ → E × E}

structure Caps (B C : ℕ → ℝ) (T : ℕ) : Prop where
  frame : ∀ i ≤ 4*T, B i ≤ 6
  inverse : ∀ i ≤ 4*T, C i ≤ 12*(T:ℝ)

theorem central (h : Chain A (4*T) v j B C r ε D 1 U V) (bnd : Caps B C T)
    (hs : Scale T s) (e : Precision s ε D U V) :
    Chain A (4*T) v j B C (radius s) ε D 1 U V := by
  refine ⟨h.control,h.check,h.join,fun k hk ↦ hs.tiny hk.le (bnd.frame k hk.le),?_⟩
  intro k hk
  exact hs.increase hk
    ⟨(h.control k hk.le).B_nonneg,bnd.frame k hk.le⟩
    ⟨(h.control _ hk).C_nonneg,bnd.inverse _ hk⟩ e

theorem onStep (h : Chain A (4*T) v j B C r ε D 1 U V) (bnd : Caps B C T)
    (hs : Scale T s) (e : Precision s ε D U V) (hx : Follows A x 0 (years (4*T)))
    (init : ‖x 0 - (v 0).center‖ ≤ U) (hi : i < 4*T) :
    ∀ t ∈ window, ‖(x (years i + t)).1 - ((j i).center t).1‖ ≤ allowance s := by
  have c := central h bnd hs e
  have c0 := h.control 0 (Nat.zero_le _)
  have h0 := c0.start ((mul_le_mul_of_nonneg_left init c0.C_nonneg).trans
    (hs.initial (bnd.inverse 0 (Nat.zero_le _)) c0.C_nonneg e))
  obtain ⟨w, hw, hstart⟩ := c.vertex h0 hi.le rfl (hx.restrict (years_mono hi.le))
  have hend := hx.restrict (years_mono hi)
  rw [years_succ] at hend
  have hj := h.join i hi
  rw [hj.start,hj.initial] at hstart
  have hz := (h.check i hi).displacement (hend.last (years_nonneg _))
  rw [hstart] at hz
  intro t ht
  exact ((h.check i hi).position hw (c.small i hi) hz ht).trans
    (hs.width hi.le (bnd.frame i hi.le) e)

end SJSUShear
end
