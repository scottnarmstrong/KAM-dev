/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.Joint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Coordinatewise formulation of the proposed no-crossing conclusion.
The initial radii and time intervals are explicit. The long version
still requires the tests on both trajectories.
-/

public section
noncomputable section
namespace SJSULP
open Set SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Canonical SJSUAnalysis.Orbital
open SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open KAM.Planetary (bodyVector planeLength keplerAxis keplerEccVector
  IsMovingSolutionOn MovingUniqueOn)

@[expose] def Cube (z : Phase 2) (ρ : ℝ) :=
  ∀ k, |z.1 k-anchor.1 k| ≤ ρ ∧ |z.2 k-anchor.2 k| ≤ ρ

theorem Cube.bound {z : Phase 2} {ρ : ℝ} (h : Cube z ρ) (hr : 0 ≤ ρ) :
    ‖z-anchor‖ ≤ ρ := by
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg hr).mpr fun i => (h i).1)
    ((pi_norm_le_iff_of_nonneg hr).mpr fun i => (h i).2)

@[expose] def NoCrossing (z₀ : Phase 2) (T : ℝ) :=
  ∃ z, z 0 = z₀ ∧ IsMovingSolutionOn ν μ (Icc (-T) T) z ∧ MovingUniqueOn ν μ (Icc (-T) T) z ∧
    ∀ t ∈ Icc (-T) T,
      (∀ j, (target j).lo ≤ keplerAxis ν (z t) j ∧ keplerAxis ν (z t) j ≤ (target j).hi) ∧
      (∀ j, (target j).emin ≤ planeLength (keplerEccVector ν (z t) j) ∧
        planeLength (keplerEccVector ν (z t) j) ≤ (target j).emax) ∧
      (∀ j : Fin 3, 485784/100000 ≤ planeLength (bodyVector (z t).1 j)) ∧
      (∀ i j : Fin 3, i ≠ j → 306284/100000 ≤
        planeLength (bodyVector (z t).1 i - bodyVector (z t).1 j))

theorem solar (i : Fin 3) : 485784/100000 ≤ (bands i).peri := by
  fin_cases i <;> norm_num [bands,three,asBand,PlanarSummary.targetJ,
    PlanarSummary.targetS,PlanarSummary.targetU,Band.peri]

theorem separated {i j : Fin 3} (h : i < j) : 306284/100000 ≤ (bands j).peri - (bands i).apo := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [bands,three,asBand,PlanarSummary.targetJ,PlanarSummary.targetS,
    PlanarSummary.targetU,Band.peri,Band.apo] at h ⊢

theorem noCrossing {z₀ : Phase 2} {a b T : ℝ}
    (h : PlanarBridge.FourBody ν μ z₀ a b bands millionFloors) (ha : a ≤ -T) (hb : T ≤ b) :
    NoCrossing z₀ T := by
  obtain ⟨z,hz,ode,unique,_,all⟩ := joint h
  have sub := Icc_subset_Icc ha hb
  refine ⟨z,hz,⟨fun t ht => ode.1 t (sub ht),fun t ht => ode.2 t (sub ht)⟩,?_,?_⟩
  · intro U w ho hc hzero hstart hw t ht
    exact unique U w ho hc hzero hstart hw t ⟨ht.1,sub ht.2⟩
  intro t ht
  obtain ⟨p,q,_⟩ := all t (sub ht)
  refine ⟨fun j => (q j).2.1,fun j => (q j).2.2,fun j => (solar j).trans (p j).2.2.1,?_⟩
  intro i j hne
  rcases hne.lt_or_gt with hij|hji
  · exact (separated hij).trans
      ((sub_le_sub (p j).2.2.1 (p i).2.2.2).trans (len_lower_rev _ _))
  · exact (separated hji).trans
      ((sub_le_sub (p i).2.2.1 (p j).2.2.2).trans (len_lower _ _))

theorem shortNoCrossing {z : Phase 2} (hz : Cube z (6/10^25)) : NoCrossing z (l/4) :=
  noCrossing (PlanarBridge.shortBox (hz.bound (by norm_num))) le_rfl le_rfl

theorem millionNoCrossing (h : SJSUPacked.FullTest) {z : Phase 2} (hz : Cube z (7/10^24)) :
    NoCrossing z (l*1000000) :=
  noCrossing (PlanarBridge.fullMillionBox h (hz.bound (by norm_num)))
    (by rw [mul_neg]) le_rfl

end SJSULP
end
