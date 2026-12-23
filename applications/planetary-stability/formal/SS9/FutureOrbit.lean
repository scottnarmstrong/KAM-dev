/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Horizons
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consequences of the long-term comparisons in Julian years

Each theorem is conditional on the mesh, including its initial centre,
its duration and the distance tests. No million-year mesh is asserted.
-/

@[expose] public section
noncomputable section
namespace SS9.Horizons
open Set Data

variable {N : ℕ} {m : Mesh (Configuration 3)} {T ρ η : ℝ}

/-- The conclusion concerns every specified state in the original component box.
The phase-space norm uses physical velocities in AU per Julian year. -/
def Tracks (m : Mesh (Configuration 3)) (N : ℕ) (T ρ η : ℝ) : Prop :=
  ∀ x₀ : State 3, ‖x₀ - initial‖ ≤ ρ →
    ∃ x, x 0 = x₀ ∧ Follows acceleration x 0 T ∧
      (∀ y, y 0 = x₀ → Follows acceleration y 0 T → EqOn x y (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Separated (x t).1) ∧
      ∀ i < N, ∀ t ∈ Icc 0 (m.width i),
        ‖(x ((m.time i + t)/32)).1 - ((m.arc i).state t).1‖ ≤ η

theorem physical {p : Budget} {ε D R : ℝ} {b : Barrier}
    (valid : m.Checked (newton kappa masses) (newtonJac kappa masses) p N)
    (est : Barrier.Estimates m (newton kappa masses) (newtonJac kappa masses) p ε D N)
    (start : (m.node 0).center = stored) (finish : m.time N = 32*T)
    (dist : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1)
    (fits : b.Fits (32*T) R) (rate : b.Governs p ε D R)
    (entry : p.C * (ρ + stateUnit) ≤ b.a - b.d) (tube : (p.resize R).reach ≤ η) :
    Tracks m N T ρ η := by
  intro x₀ box
  have box' : ‖scale (1/32) x₀ - epoch‖ ≤ ρ := by
    have r := (scale_shrinks x₀ initial).trans box
    rw [show scale (1/32) initial = epoch by simp [scale,initial,smul_smul]] at r
    exact r
  have close : ‖epoch - (m.node 0).center‖ ≤ stateUnit := start.symm ▸ rounding
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add box' close)
  have size := fits.range (t := 0) ⟨le_rfl, valid.start ▸
    (valid.mono (Nat.zero_le N) le_rfl).trans finish.le⟩
  have pos : 0 ≤ p.C := (rate.valid _ size).c
  have init : ‖(m.node 0).coeff (scale (1/32) x₀)‖ ≤ b.a - b.d :=
    ((valid.checks 0 valid.positive).left.backward _).trans
      ((mul_le_mul_of_nonneg_left h pos).trans entry)
  obtain ⟨z,hz,dz,unique,away,_,near⟩ :=
    Barrier.continued parameters valid est finish.le fits rate dist init
  refine ⟨rescale 32 z,?_,dz.rescale (by norm_num) finish.symm,?_,?_,?_⟩
  · simp only [rescale,mul_zero,hz,scale_inverse]
  · intro y hy dy
    unfold acceleration at dy
    have s := dy.rescale (r := 1/32) (U := 32*T) (by norm_num) (by ring)
    rw [show (1/32)^2 * (32^2 * kappa) = kappa by ring, ← finish] at s
    have eq := unique _ (by simp only [rescale,mul_zero,hy]) s
    intro t ht
    have ht' : 32*t ∈ Icc 0 (m.time N) := by
      rw [finish]
      exact ⟨mul_nonneg (by norm_num) ht.1, mul_le_mul_of_nonneg_left ht.2 (by norm_num)⟩
    rw [rescale,eq ht',rescale,show 1/32 * (32*t) = t by ring,scale_inverse]
  · intro t ht
    apply away
    rw [finish]
    exact ⟨mul_nonneg (by norm_num) ht.1, mul_le_mul_of_nonneg_left ht.2 (by norm_num)⟩
  · intro i hi t ht
    rw [rescale,show 32 * ((m.time i + t) / 32) = m.time i + t by ring]
    exact (near i hi t ht).trans tube

theorem million_pointwise
    (valid : m.Checked (newton kappa masses) (newtonJac kappa masses) millionBudget N)
    (start : (m.node 0).center = stored) (finish : m.time N = 32*1000000)
    (dist : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1) :
    Tracks m N 1000000 (52/10^31) (55/10^19) :=
  physical valid (Or.inl ⟨rfl,rfl⟩) start finish dist
    point_fits point_rate point_entry point_position

theorem million_mean
    (valid : m.Checked (newton kappa masses) (newtonJac kappa masses) meanBudget N)
    (prim : ∀ i < N, (m.arc i).Mean (newton kappa masses) (newtonJac kappa masses)
      (m.width i) (8/10^42) (6/10^19))
    (start : (m.node 0).center = stored) (finish : m.time N = 32*1000000)
    (dist : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1) :
    Tracks m N 1000000 (64/10^31) (55/10^19) :=
  physical valid (Or.inr prim) start finish dist mean_fits mean_rate mean_entry mean_position

theorem ten_million_mean
    (valid : m.Checked (newton kappa masses) (newtonJac kappa masses) longBudget N)
    (prim : ∀ i < N, (m.arc i).Mean (newton kappa masses) (newtonJac kappa masses)
      (m.width i) (8/10^42) (6/10^19))
    (start : (m.node 0).center = stored) (finish : m.time N = 32*10000000)
    (dist : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1) :
    Tracks m N 10000000 (12/10^32) (28/10^20) :=
  physical valid (Or.inr prim) start finish dist long_fits long_rate long_entry long_position

end SS9.Horizons
end
end
