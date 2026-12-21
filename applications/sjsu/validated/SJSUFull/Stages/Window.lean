/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.LongQuadratic.Charges
import Mathlib.Tactic.NormNum

/-!
A radius schedule for the quadratic proof. Each time interval uses its own
upper radius in the error estimate. The radius at a common endpoint is
shared. A change of upper radius does not reset the accumulated error.
-/

public section
noncomputable section
namespace SJSUQuadratic.Stages
open SJSUReplay Long Long.Design

structure Schedule (d : Design) (n : ℕ) (s t : ℝ) (r cap : ℕ → ℝ) : Prop where
  start : r 0 = s
  stop : r n = t
  vertex : ∀ i, i ≤ n → d.B*r i+d.H*r i^2 ≤ 1/10^7
  position : ∀ i, i < n →
    Trial.size d.B d.H D d.L (cap i) + Trial.cost ε D d.L d.B d.H (cap i)/30 ≤ 1/100
  step : ∀ i, i < n → Allowance ε D d.L d.B d.H d.C d.H
    (Giga.U i) (Giga.V i) d.W (r i) (r (i+1)) (cap i)

@[expose] def Covers (d : Design) (n : ℕ) (s t : ℝ) : Prop :=
  ∃ r cap, Schedule d n s t r cap

/-- Only the length and the two coordinate radii change from one stage to the next. -/
@[expose] def part (d : Design) (k : ℕ) (s t : ℝ) : Design :=
  { d with plan := { d.plan with blocks := k }, r := s, R := t }

variable {d : Design} {n k : ℕ} {s t : ℝ}

theorem extend_step {x y z R : ℝ} {i : ℕ}
    (h : Allowance ε D d.L d.B d.H d.C d.H (Giga.U i) (Giga.V i) d.W x y R)
    (hy : y ≤ z) (hz : z ≤ R) :
    Allowance ε D d.L d.B d.H d.C d.H (Giga.U i) (Giga.V i) d.W x z R :=
  ⟨h.small,h.monotone.trans hy,hz,h.size,h.contraction,h.increment.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hy x) (sub_nonneg.mpr h.contraction.le))⟩

/-- Spend any unused allowance on the last tick, so that the next
stage starts with exactly the radius stated at the common endpoint. -/
theorem finish (h : d.Fits) (hn : 0 < d.plan.ticks) :
    Covers d d.plan.ticks d.r d.R := by
  let r (i : ℕ) := if i < d.plan.ticks then d.radius i else d.R
  refine ⟨r,fun _ => d.R,?_,?_,?_,fun _ _ => h.position,?_⟩
  · simp only [r,ite_eq_left hn,d.atZero]
  · simp [r]
  · intro i hi
    dsimp only [r]
    split
    · exact h.vertex hi
    exact h.small
  intro i hi
  dsimp only [r]
  rw [ite_eq_left hi]
  have e := h.allowance hi
  split
  · exact e
  exact extend_step (d := d) e e.cap le_rfl

theorem single (hk : 0 < k) (h : (part d k s t).Fits) : Covers d (10000*k) s t := by
  obtain ⟨r,R,f⟩ := finish h (Nat.mul_pos (by decide : 0 < 10000) hk)
  exact ⟨r,R,f.start,f.stop,f.vertex,f.position,f.step⟩

end SJSUQuadratic.Stages
end
