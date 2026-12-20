/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.SumForces
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The two alternative integer checks both suffice. Each step may use
the coefficient masks or the weighted sums with auxiliary squared distances. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis SJSUAnalysis.PlanarModel
namespace SumTest

structure Probes (g : ℤ) (m : Masses) (x : Track) (y : Table) (p : Family)
    (b : Squares) : Prop where
  stateGrid : OnGrid x 74 165
  frameGrid : ∀ i, OnGrid (y i) 44 99
  tests : EdgeSums x g b p
  trajectory : ∀ i a, positionSum x p m i a = true
  transport : ∀ j i a, tangentSum (y j) p m i a = true

variable {x : Track} {y : Table} {p : Family} {g : ℤ} {κ : ℝ} {a : Masses} {b : Squares}

theorem Probes.valid (h : Probes g a x y p b) (hk : κ ∈ Icc (39:ℝ) 40)
    (hg : |κ - (g:ℝ)/2^160| ≤ 1/2^160) (hm : ∀ i, (a i).natAbs ≤ 2^160) :
    PathTests κ (mass a) planarTolerance (edges b p) (stepPath x y) := by
  refine ⟨fun t _ ↦ (arc_deriv x 160 t).hasDerivWithinAt,?_,
    fun t _ w ↦ (step_deriv x y t w).hasDerivWithinAt,h.tests.pass h.stateGrid rfl hk hg,
    fun _ ht ↦ center_pass h.stateGrid h.tests hm h.trajectory rfl rfl ht,?_,?_⟩
  · exact fun t _ ↦ (atTime_deriv (speed (speed x)) 160 t).continuousAt.continuousWithinAt
  · intro t ht w
    change ‖(combine (fun i ↦ arc (y i) 96 t) w).1‖ ≤ _
    rw [combine_fst]
    exact (combined_bound (z := fun i ↦ atTime (y i) 96 t)
      (fun i ↦ position_col (h.frameGrid i) ht) w).trans_eq
      (by norm_num [planarTolerance])
  intro t ht w
  change ‖approximateTangent (family x p) (mass a) t (combine (fun i ↦ arc (y i) 96 t) w).1 -
    combine (fun i ↦ atTime (speed (speed (y i))) 96 t) w‖ ≤ _
  rw [combine_fst,tilt_sum,combined_sub]
  apply (combined_bound (r := 9/10^18) _ w).trans
  · exact mul_le_mul_of_nonneg_right (by norm_num [planarTolerance]) (norm_nonneg w)
  exact fun i ↦ column_pass (h.frameGrid i) h.tests hm (h.transport i) ht

end SumTest

/-- Only numerical data, including the two adjacent integer vertices.
The more economical mask test remains available on any step. -/
structure EitherStep (d : Data) (u v : Corner) : Prop where
  joins : Connections d.x d.y u v
  test : StepTest d u v ∨ ∃ b : SumTest.Squares,
    SumTest.Probes solarI massesI d.x d.y d.p b

theorem EitherStep.valid {d : Data} {u v : Corner} (h : EitherStep d u v) :
    ∃ b, PathTests (l^2) m planarTolerance b (path d) := by
  rcases h.test with ht | ⟨b,hb⟩
  · exact ⟨_,ht.valid⟩
  rw [← mass_matches]
  exact ⟨_,hb.valid masses.gm solar_matches mass_size⟩

end SJSUPacked
end
