/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Flat
public import KAM.Planetary.Spatial.Field
public import KAM.ODE.Hamiltonian
public import KAM.ODE.Uniqueness

/-! Interface to the project's spatial Hamiltonian and overlap uniqueness. -/
public section
noncomputable section
namespace SJSUAnalysis.SpatialBridge
open Set KAM KAM.Planetary KAM.Planetary.Spatial
open SJSUAnalysis.Canonical SJSUAnalysis.Edge
variable {ν : Fin 3 → ℝ} {μ t a b : ℝ} {z : State 3}

theorem collision (hz : Apart z.1 2 1) : SpatialNoCollision (n := 3) (pack z).1 := by
  change (∀ i, 0 < len (blocks (flatten z.1) i)) ∧
    ∀ i k, i ≠ k → 0 < len (blocks (flatten z.1) i - blocks (flatten z.1) k)
  rw [blocks_flatten]
  exact ⟨fun i ↦ lt_of_lt_of_le (by norm_num) ((hz.1 i).trans (norm_le_len _)),
    fun i k ne ↦ lt_of_lt_of_le zero_lt_one ((hz.2 i k ne).trans (norm_le_len _))⟩

theorem field_blocks (ν : Fin 3 → ℝ) (μ : ℝ) (hz : Apart z.1 2 1) :
    unpack (hamiltonianVectorField (spatialHamiltonian ν μ) (pack z)) =
      (speed μ ν z.2,momentumRate μ ν z.1) := by
  have he : (fun j ↦ bodyVector3 (n := 3) (pack z).1 j) = z.1 := blocks_flatten _
  have hp (i : Fin 3) : bodyVector3 (n := 3) (pack z).2 i = z.2 i := congrFun (blocks_flatten _) i
  apply Prod.ext
  · funext i
    change bodyVector3 (n := 3) (hamiltonianVectorField (spatialHamiltonian ν μ) (pack z)).1 i =
      speed μ ν z.2 i
    rw [bodyVector3_hamiltonianVectorField_spatial_fst ν μ (collision hz)]
    simp only [hp,speed]
  · funext i
    change bodyVector3 (n := 3) (hamiltonianVectorField (spatialHamiltonian ν μ) (pack z)).2 i =
      momentumRate μ ν z.1 i
    rw [bodyVector3_hamiltonianVectorField_spatial_snd ν μ (collision hz),he]
    rfl

theorem solution {p : ℝ → State 3}
    (h : ∀ t ∈ Icc a b, Apart (p t).1 2 1 ∧ BlockEquation μ ν p t) :
    IsSpatialMovingSolutionOn ν μ (Icc a b) (fun s ↦ pack (p s)) := by
  refine ⟨?_,fun _ ht ↦ collision (h _ ht).1⟩
  intro t ht
  exact ⟨mem_univ _,differentiableAt_spatialHamiltonian ν μ (collision (h t ht).1),
    flat_derivative (h t ht).2 (field_blocks ν μ (h t ht).1)⟩

private theorem solutionIn {J : Set ℝ} {p : ℝ → KAM.Planetary.Phase (3*3)}
    (h : IsSpatialMovingSolutionOn ν μ J p) :
    KAM.ODE.IsSolutionIn (hamiltonianVectorField (spatialHamiltonian ν μ))
      (spatialCollisionFreeDomain 3) J p :=
  fun _ ht ↦ ⟨h.2 _ ht,(h.1 _ ht).2.2⟩

theorem unique {p : ℝ → KAM.Planetary.Phase (3*3)}
    (hi : 0 ∈ Icc a b) (h : IsSpatialMovingSolutionOn ν μ (Icc a b) p) :
    SpatialMovingUniqueOn ν μ (Icc a b) p := by
  intro U w _ hc hU hw hs t ht
  have hW := isOpen_spatialCollisionFreeDomain 3
  have hF := KAM.ODE.ham_smooth_c1 hW
    ((analyticOnNhd_spatialHamiltonian ν μ).contDiffOn hW.uniqueDiffOn)
  exact KAM.ODE.gen_uniqueness_inter hW hF (convex_iff_ordConnected.mp hc)
    ordConnected_Icc ⟨hU,hi⟩ (solutionIn hs) (solutionIn h) hw ht

end SJSUAnalysis.SpatialBridge
end
