/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Oscillation
public import SJSUFull.Shear.Tangent
public import SJSUFull.Shear.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Here the only fidelity test on the frames uses one-step changes of
explicit tangent vectors in the proposed coordinates.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis SJSUBasis.Radius Finset Set

abbrev Projection (d : ℕ) := ℕ → State d →L[ℝ] State d

variable {d T : ℕ} {κ ρ : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d}
variable {P : Projection d} {p : Trial} {δ : ℕ → ℝ}

/-- The transformed scale variation centered at time j and read at time i. -/
@[expose] def column (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (P : Projection d)
    (j i : ℕ) := P i (tangent κ c x (time j) (time i))

/-- The local bound applies to each of the scaling directions. -/
structure Accurate (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d)
    (P : Projection d) (δ : ℕ → ℝ) (T : ℕ) : Prop where
  size : ∑ i ∈ range (4*T), δ i ≤ 1/101
  positive : ∀ i < 4*T, 0 ≤ δ i
  step : ∀ j ≤ 4*T, ∀ i < 4*T,
    ‖column κ c x P j (i+1) - column κ c x P j i‖ ≤ δ i * ‖column κ c x P j i‖

/-- Elementary bounds for the coordinate maps and their inverses. -/
structure Frame (P : Projection d) (p : Trial) (T : ℕ) : Prop where
  g : ‖P 0‖ ≤ p.g
  b : ∀ i ≤ 4*T, 0 ≤ p.b i ∧ p.b i ≤ 6
  c : ∀ i < 4*T, ‖P (i+1)‖ ≤ p.c i
  cap : ∀ i ≤ 4*T, ‖P i‖ ≤ 12*(T:ℝ)
  recover : ∀ i ≤ 4*T, ∀ z, ‖z‖ ≤ p.b i * ‖P i z‖

/-- Positive part of the linear error estimate in the plane. -/
structure Recurrence (p : Trial) (T : ℕ) (ρ : ℝ) : Prop where
  initial : ρ * p.g ≤ p.r 0
  tube : ∀ i < 4*T, p.b i * p.r i ≤ 1
  advance : ∀ i < 4*T,
    p.r i + (64/135) * (p.b i)^2 * p.c i * (p.r i)^2 ≤ p.r (i+1)

theorem Frame.product (h : Frame P p T) {z : State d} (hz : 0 < ‖z‖)
    {i : ℕ} (hi : i ≤ 4*T) : 1 ≤ p.b i * ‖P i‖ := by
  apply le_of_mul_le_mul_right _ hz
  rw [one_mul,mul_assoc]
  exact (h.recover i hi z).trans (mul_le_mul_of_nonneg_left
    ((P i).le_opNorm z) (h.b i hi).1)

theorem Frame.progress (ht : 2000 ≤ T) (h : Frame P p T) (r : Recurrence p T ρ)
    {z : State d} (hz : 0 < ‖z‖) : Progress p T ρ := by
  refine ⟨?_,r.initial,?_,fun i hi ↦ (norm_nonneg _).trans (h.c i hi),r.tube,r.advance⟩
  · have hb := (h.b 0 (Nat.zero_le _)).2
    have hu := mul_le_mul hb h.g (norm_nonneg _) (by norm_num)
    linarith [h.product hz (Nat.zero_le _)]
  · intro i hi
    have hp : (0:ℝ) < T := by linarith [years ht]
    exact (div_le_iff₀ (by positivity)).mpr ((h.product hz hi.le).trans
      (mul_le_mul_of_nonneg_left (h.cap i hi.le) (h.b i hi.le).1))

@[expose] def gain (P : Projection d) (p : Trial) (i j : ℕ) :=
  (101/100) * p.b i * ‖P j‖

theorem Frame.fits (h : Frame P p T) : Fits (gain P p) p T := by
  have hp (i : ℕ) (hi : i < 4*T) : 0 ≤ (101/100) * p.b i :=
    mul_nonneg (by norm_num) (h.b i hi.le).1
  exact ⟨fun i hi ↦ mul_le_mul_of_nonneg_left h.g (hp i hi),
    fun i hi j hj ↦ mul_le_mul_of_nonneg_left (h.c j hj) (hp i hi)⟩

end SJSUShear
end
