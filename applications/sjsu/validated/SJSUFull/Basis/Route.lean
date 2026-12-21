/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Near
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Grouping a common error bound on each block and composing blocks in
either direction. The final statement accepts a rounded rational bound.
-/

public section
noncomputable section
namespace SJSUBasis
variable {n : Nat} {F G : Vec n → Vec n} {a b d : ℝ} {k : Nat}

inductive Step (d : ℝ) : (Vec n → Vec n) → Prop where
  | forward {F : Vec n → Vec n} : Defect F d → Step d F
  | reverse {F G : Vec n → Vec n} : Defect F d → (∀ x, F (G x) = x) → Step d G

inductive Steps (d : ℝ) : Nat → (Vec n → Vec n) → Prop where
  | nil : Steps d 0 id
  | next {k : Nat} {F G : Vec n → Vec n} : Steps d k F → Step d G → Steps d (k+1) (G ∘ F)

theorem Step.near (h : Step d F) (hd : 0 ≤ d) (hs : d < 1) :
    Near F (1/(1-d)) := by
  have hp := sub_pos.mpr hs
  have v : 1 ≤ 1/(1-d) := (le_div_iff₀ hp).mpr (by linarith)
  have w : 1 ≤ (1-d)*(1/(1-d)) := by rw [mul_one_div_cancel hp.ne']
  cases h with
  | forward hf => exact hf.forward v w
  | reverse hf hg => exact hf.reverse hg v w

theorem Steps.near (h : Steps d k F) (hd : 0 ≤ d) (hs : k*d < 1) :
    Near F (1/(1-k*d)) := by
  induction h with
  | nil => simpa using (identity (n := n))
  | @next k A B _ hb ih =>
    rw [Nat.cast_add,Nat.cast_one] at hs ⊢
    have nonneg : 0 ≤ (k : ℝ)*d := mul_nonneg k.cast_nonneg hd
    have ha := ih (by linarith)
    refine (ha.comp (hb.near hd (by linarith))).mono ?_
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr hs) (by nlinarith [mul_nonneg nonneg hd])

inductive Route : ℝ → (Vec n → Vec n) → Prop where
  | stride {d : ℝ} {k : Nat} {F : Vec n → Vec n} {a : ℝ} :
      Steps d k F → 0 ≤ d → k*d < 1 → 1/(1-k*d) ≤ a → Route a F
  | append {F G : Vec n → Vec n} {a b t : ℝ} :
      Route a F → Route b G → a*b ≤ t → Route t (G ∘ F)

theorem Route.near (h : Route a F) : Near F a := by
  induction h with
  | stride hs hd hk hb => exact (hs.near hd hk).mono hb
  | append _ _ hb hi hj => exact (hi.comp hj).mono hb

variable {w : Witness n} {U : Vec n → Vec n} {L : ℤ}

structure Between (w : Witness n) (U : Vec n → Vec n) : Prop where
  maps : ∃ T M, Route T M ∧ (T-1)*(w.q : ℝ) ≤ w.p ∧
    ∀ x, U (applyMatrix w.input x) w.target = row (read w.row) (M x)

theorem Between.transport (h : Between w U) (hq : (0 : ℝ) < w.q) :
    Transport w U := by
  obtain ⟨T,M,path,bound,rep⟩ := h.maps
  refine ⟨M,rep,?_⟩
  intro x r hr hx i
  have step := path.near.error.bound x r hr hx i
  refine (mul_le_mul_of_nonneg_right step hq.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left bound hr

theorem route_lower {B C : ℝ} (hc : test w L = true) (h : Between w U)
    (hf : Factors U B C) : (L : ℝ) ≤ B*C :=
  lower hc (h.transport (checked hc).q) hf

end SJSUBasis
end
