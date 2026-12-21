/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Here s is the reciprocal of the number of years. The radius is for
the central solution alone. No uncertainty in the input is charged to it.
-/

public section
noncomputable section
namespace SJSUShear
open Set SJSUAnalysis

structure Precision (s ε D U V : ℝ) : Prop where
  state : ε ∈ Icc 0 (2/10^8 * s^4)
  linear : D ∈ Icc 0 (2/10^4 * s^2)
  positions : U ∈ Icc 0 (s^4/10^10)
  frames : V ∈ Icc 0 (s^2/10^6)

@[expose] def radius (s : ℝ) (i : ℕ) := (s^2 + i*s^3)/10^7

@[expose] def allowance (s : ℝ) := 9*s^2/10^6

variable {T i : ℕ} {s ε D U V B C : ℝ}

structure Scale (T : ℕ) (s : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1
  unit : T*s = 1

theorem Scale.inv (ht : 2000 ≤ T) : Scale T (T:ℝ)⁻¹ := by
  have hp : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have he : (0:ℝ) < T := by linarith
  exact ⟨inv_pos.mpr he, inv_le_one_of_one_le₀ hp, mul_inv_cancel₀ he.ne'⟩

theorem Scale.pow (h : Scale T s) : s^4 ≤ s^2 ∧ s^2 ≤ 1 := by
  have h2 := pow_le_one₀ h.pos.le h.small (n := 2)
  exact ⟨by nlinarith [sq_nonneg s],h2⟩

theorem Scale.radii (h : Scale T s) (hi : i ≤ 4*T) :
    radius s i ∈ Icc 0 (s^2/10^6) := by
  have hs := h.pos
  have hn : (i:ℝ) ≤ 4*T := by exact_mod_cast hi
  unfold radius
  constructor
  · positivity
  have he := mul_le_mul_of_nonneg_right hn (show 0 ≤ s^3 by positivity)
  have hu := congrArg (fun z : ℝ ↦ z*s^2) h.unit
  linarith [sq_nonneg s]

theorem Scale.allow (h : Scale T s) :
    0 < allowance s ∧ 2*allowance s ≤ 1/100 := by
  unfold allowance
  have := h.pos
  exact ⟨by positivity,by linarith [h.pow.2]⟩

theorem Scale.tiny (h : Scale T s) (hi : i ≤ 4*T) (hb : B ≤ 6) :
    B * radius s i ≤ 1/1000 := by
  have hr := h.radii hi
  linarith [mul_le_mul_of_nonneg_right hb hr.1,h.pow.2,hr.2]

theorem Scale.width (h : Scale T s) (hi : i ≤ 4*T) (hb : B ≤ 6)
    (e : Precision s ε D U V) : ell B ε (radius s i) ≤ allowance s := by
  have hr := h.radii hi
  unfold ell allowance
  linarith [mul_le_mul_of_nonneg_right hb hr.1,hr.2,e.state.2,h.pow.1,sq_nonneg s]

theorem Scale.cap (h : Scale T s) (hc : C ≤ 12*(T:ℝ)) : C*s ≤ 12 := by
  linarith [mul_le_mul_of_nonneg_right hc h.pos.le,h.unit]

theorem Scale.initial (h : Scale T s) (hc : C ≤ 12*(T:ℝ)) (hp : 0 ≤ C)
    (e : Precision s ε D U V) : C*U ≤ radius s 0 := by
  have he := mul_le_mul_of_nonneg_left e.positions.2 hp
  have hu := mul_le_mul_of_nonneg_right (h.cap hc)
    (show 0 ≤ s^3 by have := h.pos; positivity)
  have hm := mul_le_mul_of_nonneg_right h.small (sq_nonneg s)
  unfold radius
  rw [Nat.cast_zero]
  linarith [sq_nonneg s]

theorem Scale.charge (h : Scale T s) (hc : C ≤ 12*(T:ℝ)) (hp : 0 ≤ C)
    (e : Precision s ε D U V) :
    C * (4*(D+48*allowance s)/15 + V) ≤ s/420 := by
  have he := mul_le_mul_of_nonneg_right (h.cap hc) h.pos.le
  unfold allowance
  linarith [mul_le_mul_of_nonneg_left e.linear.2 hp,
    mul_le_mul_of_nonneg_left e.frames.2 hp,h.pos]

end SJSUShear
end
