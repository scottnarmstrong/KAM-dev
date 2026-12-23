/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Propagation budget for the ten-body computation

Time is in units of one thirty-second of a Julian year. The norm on the
phase space is a component maximum. We sum increments in proportion to
step duration, so replacing a step by two half steps costs no extra time.
-/

@[expose] public section
noncomputable section
namespace SS9

/-- State and matrix grids. -/
def stateUnit : ℝ := 1 / 2^160
def matrixUnit : ℝ := 1 / 2^96

/-- Uniform local data and the radius in coordinates of the moving frame. -/
structure Budget where
  B : ℝ
  C : ℝ
  ε : ℝ
  D : ℝ
  R : ℝ

namespace Budget

/-- Continuous position bound on a step. -/
def reach (p : Budget) : ℝ :=
  ((1 + 1/4) * p.B * p.R + 1/4 * (8 * stateUnit) + (1/4)^2 * p.ε / 2) / (3/4)

/-- Extra forcing for the difference after subtracting the linear variation. -/
def forcing (p : Budget) : ℝ :=
  p.ε + p.D * p.R + 80 * p.reach^2

/-- Allowance for the speed mismatch at the left endpoint. -/
def joinError (p : Budget) : ℝ :=
  8 * stateUnit + (8 * 54 * matrixUnit) * p.R

/-- Increment per unit of scaled time. -/
def rate (p : Budget) : ℝ :=
  p.C * ((p.forcing + 8 * p.joinError) / (3/4))

/-- The arithmetic assumptions used by local existence and comparison. -/
structure Admissible (p : Budget) : Prop where
  b : 0 ≤ p.B
  c : 0 ≤ p.C
  eps : 0 ≤ p.ε
  linear : 0 ≤ p.D
  radius : 0 ≤ p.R
  start : p.B * p.R + 8 * stateUnit ≤ 1/10000
  defect : p.ε ≤ 1/10000
  tube : p.reach < 1/1000

theorem state_nonneg : 0 ≤ stateUnit := by norm_num [stateUnit]
theorem matrix_nonneg : 0 ≤ matrixUnit := by norm_num [matrixUnit]

variable {p : Budget}

theorem forcing_nonneg (h : p.Admissible) : 0 ≤ p.forcing :=
  add_nonneg (add_nonneg h.eps (mul_nonneg h.linear h.radius))
    (mul_nonneg (by norm_num) (sq_nonneg _))

theorem join_nonneg (h : p.Admissible) : 0 ≤ p.joinError :=
  add_nonneg (mul_nonneg (by norm_num) state_nonneg)
    (mul_nonneg (mul_nonneg (by norm_num) matrix_nonneg) h.radius)

theorem rate_nonneg (h : p.Admissible) : 0 ≤ p.rate :=
  mul_nonneg h.c (div_nonneg (add_nonneg (forcing_nonneg h)
    (mul_nonneg (by norm_num) (join_nonneg h))) (by norm_num))

/-- One-sided increase when the previously accumulated error is within the cap. -/
theorem accumulated {N : ℕ} {t x : ℕ → ℝ} {a : ℝ}
    (h : p.Admissible) (ht : t 0 = 0)
    (hmono : ∀ i < N, t i ≤ t (i+1))
    (hx : x 0 ≤ a)
    (hstep : ∀ i < N, x i ≤ p.R → x (i+1) ≤ x i + (t (i+1)-t i) * p.rate)
    (hbudget : a + t N * p.rate ≤ p.R) :
    ∀ i ≤ N, x i ≤ a + t i * p.rate ∧ x i ≤ p.R := by
  have chain (i j : ℕ) (hi : i ≤ j) (hj : j ≤ N) : t i ≤ t j := by
    induction hi with
    | refl => exact le_rfl
    | @step k _ ih => exact (ih (by omega)).trans (hmono k hj)
  have terminal (i : ℕ) (hi : i ≤ N) : t i ≤ t N := chain i N hi le_rfl
  intro i hi
  suffices hx' : x i ≤ a + t i * p.rate from
    ⟨hx', hx'.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right (terminal i hi) (rate_nonneg h)) a).trans hbudget)⟩
  induction i with
  | zero => simpa only [ht, zero_mul, add_zero] using hx
  | succ k ih =>
    have hk : k ≤ N := by omega
    have cap : x k ≤ p.R :=
      (ih hk).trans ((add_le_add_right
        (mul_le_mul_of_nonneg_right (terminal k hk) (rate_nonneg h)) a).trans hbudget)
    have step := hstep k hi cap
    linarith only [step, ih hk]

end Budget
end SS9
end
end
