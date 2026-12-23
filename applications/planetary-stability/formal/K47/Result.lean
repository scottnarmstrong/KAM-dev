/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.Rounding
public import K47.Units
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The conditional physical statement

The hypotheses on the mesh require the continuous residuals of the proposed
polynomials, the separations of the proposed positions, the bounds on the
frames and exact coverage. This module does not run the integer integrator.
Time and velocity in the conclusions use Julian years.
-/

@[expose] public section
noncomputable section
namespace K47
open Set Data

/-- State at the epoch, in quarter AU and quarter AU per Julian year. -/
def initial : State 3 := scale 256 epoch

/-- Acceleration in quarter AU per squared Julian year. -/
def acceleration : Configuration 3 → Configuration 3 :=
  newton (256^2 * kappa) masses

private theorem to_scaled {x : ℝ → State 3} {T : ℝ}
    (h : Follows acceleration x 0 T) :
    Follows (newton kappa masses) (rescale (1/256) x) 0 (256*T) := by
  unfold acceleration at h
  have d := h.rescale (r := 1/256) (U := 256*T) (by norm_num) (by ring)
  rw [show (1/256)^2 * (256^2 * kappa) = kappa by ring] at d
  exact d

variable {N : ℕ} {m : Mesh (Configuration 3)} {p : Budget} {T ρ : ℝ}

/-- The basis and analytic tests are performed in the scaled units. The
conclusions refer to the unscaled orbit, including continuous position bounds. -/
theorem physical_confinement
    (valid : m.Checked (newton kappa masses) (newtonJac kappa masses) p N)
    (start : (m.node 0).center = stored)
    (finish : m.time N = 256*T)
    (dist : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1)
    (hp : p.Admissible)
    (budget : p.C * (ρ + stateUnit) + (256*T) * p.rate ≤ p.R)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ ρ) :
    ∃ x, x 0 = x₀ ∧ Follows acceleration x 0 T ∧
      (∀ y, y 0 = x₀ → Follows acceleration y 0 T → EqOn x y (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Separated (x t).1) ∧
      (∀ i ≤ N, ‖scale (1/256) (x (m.time i / 256)) - (m.node i).center‖ ≤ p.B * p.R) ∧
      ∀ i < N, ∀ t ∈ Icc 0 (m.width i),
        ‖(x ((m.time i + t)/256)).1 - ((m.arc i).state t).1‖ ≤ p.reach := by
  have h₀ : ‖scale (1/256) x₀ - epoch‖ ≤ ρ := by
    have r := (scale_shrinks x₀ initial).trans box
    rw [show scale (1/256) initial = epoch by simp [scale,initial,smul_smul]] at r
    exact r
  have close : ‖epoch - (m.node 0).center‖ ≤ stateUnit := start.symm ▸ rounding
  have charge : p.C * (ρ + stateUnit) + m.time N * p.rate ≤ p.R := by
    rw [finish]
    exact budget
  obtain ⟨z,hz,dz,unique,away,vertex,tube⟩ :=
    confined_orbit parameters valid dist hp charge close h₀
  refine ⟨rescale 256 z,?_,dz.rescale (by norm_num) finish.symm,?_,?_,?_,?_⟩
  · simp only [rescale,mul_zero,hz,scale_inverse]
  · intro y hy dy
    have s := to_scaled dy
    rw [← finish] at s
    have eq := unique _ (by simp only [rescale,mul_zero,hy]) s
    intro t ht
    have ht' : 256*t ∈ Icc 0 (m.time N) := by
      rw [finish]
      exact ⟨mul_nonneg (by norm_num) ht.1, mul_le_mul_of_nonneg_left ht.2 (by norm_num)⟩
    rw [rescale, eq ht', rescale, show 1/256 * (256*t) = t by ring,scale_inverse]
  · intro t ht
    apply away
    rw [finish]
    exact ⟨mul_nonneg (by norm_num) ht.1, mul_le_mul_of_nonneg_left ht.2 (by norm_num)⟩
  · intro i hi
    have inv (w : State 3) : scale (1/256) (scale 256 w) = w := by simp [scale,smul_smul]
    rw [rescale,show 256 * (m.time i / 256) = m.time i by ring,inv]
    exact vertex i hi
  · intro i hi t ht
    rw [rescale,show 256 * ((m.time i + t) / 256) = m.time i + t by ring]
    exact tube i hi t ht

end K47
end
end
