/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Varying
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A comparison by a shifted reciprocal

The step estimate uses the radius at the right endpoint, even for the
nonlinear term. A small allowance for the longest step makes the
reciprocal upper bound valid for the resulting implicit inequality.
-/

@[expose] public section
noncomputable section
namespace SS9
open Set

/-- Only the bounds on the two frames and the two residuals enter the step tests. -/
def Budget.resize (p : Budget) (x : ℝ) : Budget := {p with R := x}

theorem Arc.Checked.resize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : Arc E} {A : E → E} {J : E → E → E} {u v : Vertex E} {p : Budget} {h : ℝ}
    (c : j.Checked A J u v p h) (x : ℝ) :
    j.Checked A J u v (p.resize x) h :=
  ⟨c.duration, ⟨c.left.forward,c.left.backward⟩, ⟨c.right.forward,c.right.backward⟩,
    c.state_deriv, c.continuous, c.basis_deriv, c.residual, c.variation, c.position,
    c.velocity, c.basis_position, c.basis_velocity, c.endpoint, c.terminal⟩

/-- The upper bound on the rate is G times the square of the shifted radius. -/
structure Barrier where
  a : ℝ
  d : ℝ
  k : ℝ
  g : ℝ

namespace Barrier

def radius (b : Barrier) (t : ℝ) : ℝ := b.a / (1 - b.k*t) - b.d
def charge (b : Barrier) (t : ℝ) : ℝ := b.g * (b.radius t + b.d)^2

/-- The last inequality accounts for the variation over a step of length at most 1/4. -/
structure Fits (b : Barrier) (T R : ℝ) : Prop where
  base : 0 ≤ b.d
  initial : b.d ≤ b.a
  slope : 0 ≤ b.k
  factor : 0 ≤ b.g
  positive : 0 < 1 - b.k*T
  terminal : b.radius T ≤ R
  slack : b.g*b.a ≤ b.k
  quarter : b.g*b.a*(b.k/4) ≤ (b.k - b.g*b.a)*(1-b.k*T)

variable {b : Barrier} {T R t u : ℝ}

@[simp] theorem zero (b : Barrier) : b.radius 0 = b.a - b.d := by
  simp [radius]

namespace Fits
variable (h : b.Fits T R)
include h

theorem denom (ht : t ≤ T) : 0 < 1 - b.k*t :=
  h.positive.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht h.slope) _)

theorem mono (htu : t ≤ u) (hu : u ≤ T) : b.radius t ≤ b.radius u := by
  apply sub_le_sub _ le_rfl
  exact div_le_div_of_nonneg_left (h.base.trans h.initial) (h.denom hu)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left htu h.slope) _)

theorem range (ht : t ∈ Icc 0 T) : b.radius t ∈ Icc 0 R := by
  have v := h.mono ht.1 ht.2
  rw [zero] at v
  exact ⟨(sub_nonneg.mpr h.initial).trans v, (h.mono ht.2 le_rfl).trans h.terminal⟩

theorem nonneg (t : ℝ) : 0 ≤ b.charge t := mul_nonneg h.factor (sq_nonneg _)

theorem ratio (hu : u ≤ T) (small : u-t ≤ 1/4) :
    b.g*b.a * (1-b.k*t) ≤ b.k * (1-b.k*u) := by
  have ga := mul_nonneg h.factor (h.base.trans h.initial)
  have short : b.k * (u-t) ≤ b.k/4 := by
    linarith only [mul_le_mul_of_nonneg_left small h.slope]
  have pay := (mul_le_mul_of_nonneg_left short ga).trans (h.quarter.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hu h.slope) 1) (sub_nonneg.mpr h.slack)))
  linarith only [pay]

theorem step (htu : t ≤ u) (hu : u ≤ T) (small : u-t ≤ 1/4) :
    b.radius t + (u-t) * b.charge u ≤ b.radius u := by
  have L := h.denom (htu.trans hu)
  have U := h.denom hu
  have ma := h.base.trans h.initial
  have pos : 0 ≤ (u-t)*b.a / ((1-b.k*u)^2 * (1-b.k*t)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr htu) ma)
      (mul_nonneg (sq_nonneg _) L.le)
  have bound : (u-t) * b.charge u ≤ b.radius u - b.radius t := by
    calc
      _ = ((u-t)*b.a / ((1-b.k*u)^2 * (1-b.k*t))) * (b.g*b.a*(1-b.k*t)) := by
        rw [charge, radius, sub_add_cancel, div_pow, ← mul_div_assoc, ← mul_div_assoc,
          div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 U.ne')
            (mul_ne_zero (pow_ne_zero 2 U.ne') L.ne')]
        ring
      _ ≤ ((u-t)*b.a / ((1-b.k*u)^2 * (1-b.k*t))) * (b.k * (1-b.k*u)) :=
        mul_le_mul_of_nonneg_left (h.ratio hu small) pos
      _ = _ := by
        rw [radius, radius, sub_sub_sub_cancel_right, div_sub_div _ _ U.ne' L.ne',
          div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 U.ne') L.ne')
            (mul_ne_zero U.ne' L.ne')]
        ring
  exact (le_sub_iff_add_le'.mp bound)

end Fits
end Barrier
end SS9
end
end
