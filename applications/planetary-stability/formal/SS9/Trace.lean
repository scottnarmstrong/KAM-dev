/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.RationalData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A finite rational premise for the physical ten-body orbit

Only indices through N are inspected. The premise for the long statement
involves sums, products, derivatives and evaluations of rational polynomials.
This file does not establish that the saved numerical run passes that test.
-/
@[expose] public section
noncomputable section
namespace SS9.Coeff
open Set

structure Trace where
  time : ℕ → ℚ
  node : ℕ → Corner 3
  segment : ℕ → Segment

structure Trace.Test (z : Trace) (l : Limits) (N : ℕ) (years : ℚ) : Prop where
  positive : 0 < N
  start : z.time 0 = 0
  stop : z.time N = 32*years
  epoch : (z.node 0).z = initialPoint
  frames : ∀ i ≤ N, FrameTest (z.node i) l.B l.inv
  steps : ∀ i < N, ArcTest (z.segment i) (z.time (i+1)-z.time i)
    solarMass planetRatios l (z.node i) (z.node (i+1))

namespace Trace.Test
variable {z : Trace} {l : Limits} {N : ℕ} {T : ℚ} (r : z.Test l N T)
include r

def mesh : Mesh (Configuration 3) where
  time i := z.time i
  node i := if h : i ≤ N then (r.frames i h).vertex else (r.frames 0 (Nat.zero_le _)).vertex
  arc i := stepPath (z.segment i).q (z.segment i).y

theorem node_at {i : ℕ} (hi : i ≤ N) : r.mesh.node i = (r.frames i hi).vertex := by
  simp only [mesh, dite_eq_left hi]

theorem width (i : ℕ) : r.mesh.width i = ((z.time (i+1)-z.time i:ℚ):ℝ) := by
  rw [Rat.cast_sub]
  rfl

theorem initial : (r.mesh.node 0).center = Data.stored := by
  rw [r.node_at (Nat.zero_le _)]
  change readPoint (z.node 0).z = _
  rw [r.epoch,grid_eq]

theorem finish : r.mesh.time N = 32*(T:ℝ) := by
  change (z.time N:ℝ) = _
  rw [r.stop,Rat.cast_mul,Rat.cast_ofNat]

theorem checked {p : Budget} (hp : p.Admissible) (valid : l.Valid p) :
    r.mesh.Checked (newton Data.kappa Data.masses) (newtonJac Data.kappa Data.masses) p N := by
  refine ⟨r.positive,?_,?_⟩
  · change (z.time 0:ℝ) = _
    rw [r.start,Rat.cast_zero]
  · intro i hi
    have mass : MassBound (ratios planetRatios) := ratios_eq.symm ▸ Data.parameters.mass
    have a := (r.steps _ hi).checked (r.frames _ hi.le) (r.frames _ hi) hp valid solar_pos mass
    rw [solar_eq, ratios_eq] at a
    rw [r.width,r.node_at hi.le,r.node_at hi]
    exact a

theorem distances (i : ℕ) (hi : i < N) (t : ℝ) (ht : t ∈ Icc 0 (r.mesh.width i)) :
    Distances ((r.mesh.arc i).state t).1 := by
  rw [r.width] at ht
  exact (r.steps _ hi).field.distances ht

/-- The state in this statement is in physical units at
the epoch. Derivatives of the arc polynomials use the scaled time. -/
theorem confinement {p : Budget} {ρ : ℝ} (hp : p.Admissible) (valid : l.Valid p)
    (bound : p.C * (ρ + stateUnit) + (32*(T:ℝ)) * p.rate ≤ p.R)
    (x₀ : State 3) (box : ‖x₀ - SS9.initial‖ ≤ ρ) :
    ∃ x, x 0 = x₀ ∧ Follows acceleration x 0 T ∧
      (∀ y, y 0 = x₀ → Follows acceleration y 0 T → EqOn x y (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 (T:ℝ), Separated (x t).1) ∧
      (∀ i ≤ N, ‖scale (1/32) (x ((z.time i:ℝ)/32)) - readPoint (z.node i).z‖ ≤ p.B * p.R) ∧
      ∀ i < N, ∀ t ∈ Icc 0 ((z.time (i+1)-z.time i:ℚ):ℝ),
        ‖(x (((z.time i:ℝ) + t)/32)).1 - read (z.segment i).q t‖ ≤ p.reach := by
  obtain ⟨x,hx,dx,unique,away,near,tube⟩ :=
    physical_confinement (r.checked hp valid) r.initial r.finish r.distances hp bound x₀ box
  refine ⟨x,hx,dx,unique,away,?_,?_⟩
  · intro i hi
    have h := near i hi
    rw [r.node_at hi] at h
    exact h
  · intro i hi t ht
    exact tube i hi t (by rwa [r.width])

end Trace.Test

def shortLimits : Limits :=
  ⟨5/10^38,5/10^35,7/10^20,7/10^17,1/10^37,2/10^18,3,80000000⟩

def millionLimits : Limits :=
  ⟨1/10^39,1/10^36,1/10^21,1/10^19,3/10^39,7/10^20,4,1000000000⟩

theorem short_limits : shortLimits.Valid shortBudget := by
  constructor <;> norm_num [shortLimits,shortBudget]

theorem million_limits : millionLimits.Valid millionBudget := by
  constructor <;> norm_num [millionLimits,millionBudget]

/-- A sufficient condition on rational data alone for the 125,000-year result. -/
theorem short_of_trace {z : Trace} {N : ℕ} (r : z.Test shortLimits N 125000)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^27) :
    ∃ x, x 0 = x₀ ∧ Follows acceleration x 0 125000 ∧
      (∀ y, y 0 = x₀ → Follows acceleration y 0 125000 → EqOn x y (Icc 0 125000)) ∧
      (∀ t ∈ Icc 0 125000, Separated (x t).1) ∧
      ∀ i ≤ N, ‖scale (1/32) (x ((z.time i:ℝ)/32)) - readPoint (z.node i).z‖ ≤
        shortBudget.B * shortBudget.R := by
  obtain ⟨x,hx,dx,unique,away,near,_⟩ :=
    r.confinement short_admissible short_limits (by simpa using short_budget) x₀ box
  norm_num only [Rat.cast_ofNat] at dx unique away
  exact ⟨x,hx,dx,unique,away,near⟩

/-- Stronger local tests for the million-year design. -/
theorem million_of_trace {z : Trace} {N : ℕ} (r : z.Test millionLimits N 1000000)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 4/10^31) :
    ∃ x, x 0 = x₀ ∧ Follows acceleration x 0 1000000 ∧
      (∀ y, y 0 = x₀ → Follows acceleration y 0 1000000 → EqOn x y (Icc 0 1000000)) ∧
      ∀ t ∈ Icc 0 1000000, Separated (x t).1 := by
  obtain ⟨x,hx,dx,unique,away,_⟩ :=
    r.confinement million_admissible million_limits (by simpa using million_budget) x₀ box
  norm_num only [Rat.cast_ofNat] at dx unique away
  exact ⟨x,hx,dx,unique,away⟩

end SS9.Coeff
end
end
