/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Flat
public import KAM.Planetary.AMD.MovingODE
public import KAM.ODE.Uniqueness
public import KAM.Frozen.Planetary.Defs.MovingUniqueOn

/-!
Interface to the unmodified planar project definitions. The body equations
come from KAM.Planetary.hamiltonianVectorField_moving. Uniqueness has the
project's overlap quantifiers.
-/
public section
noncomputable section
namespace SJSUAnalysis.PlanarBridge
open Set KAM KAM.Planetary
open SJSUAnalysis.Canonical SJSUAnalysis.Edge
variable {ν : Fin 3 → ℝ} {μ t a b : ℝ} {z : State 2}

theorem collision (hz : Apart z.1 2 1) : NoCollision (n := 3) (pack z).1 := by
  change (∀ i, 0 < len (blocks (flatten z.1) i)) ∧
    ∀ i k, i ≠ k → 0 < len (blocks (flatten z.1) i - blocks (flatten z.1) k)
  rw [blocks_flatten]
  exact ⟨fun i ↦ lt_of_lt_of_le (by norm_num) ((hz.1 i).trans (norm_le_len _)),
    fun i k ne ↦ lt_of_lt_of_le zero_lt_one ((hz.2 i k ne).trans (norm_le_len _))⟩

theorem field_blocks (ν : Fin 3 → ℝ) (μ : ℝ) (hz : Apart z.1 2 1) :
    unpack (hamiltonianVectorField (movingHamiltonian 1 1 ν μ) (pack z)) =
      (speed μ ν z.2,momentumRate μ ν z.1) := by
  have eq (i : Fin 3) (k : Fin 2) :=
    hamiltonianVectorField_moving 1 1 ν μ (collision hz) i k
  apply Prod.ext
  · funext i k
    change (hamiltonianVectorField (movingHamiltonian 1 1 ν μ) (pack z)).1
      (finProdFinEquiv (i,k)) = speed μ ν z.2 i k
    rw [(eq i k).1]
    simp only [bodyVector,pack,flatten_apply,speed,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_apply]
    ring
  · funext i k
    change (hamiltonianVectorField (movingHamiltonian 1 1 ν μ) (pack z)).2
      (finProdFinEquiv (i,k)) = momentumRate μ ν z.1 i k
    rw [(eq i k).2]
    have he : (fun j ↦ bodyVector (n := 3) (pack z).1 j) = z.1 := blocks_flatten _
    rw [he,one_mul,one_mul,mul_one]
    rfl

theorem solution {p : ℝ → State 2}
    (h : ∀ t ∈ Icc a b, Apart (p t).1 2 1 ∧ BlockEquation μ ν p t) :
    IsMovingSolutionOn ν μ (Icc a b) (fun s ↦ pack (p s)) := by
  apply ((moving_ode ν μ).2.2 _ _).mpr
  intro t ht
  exact ⟨collision (h t ht).1,flat_derivative (h t ht).2 (field_blocks ν μ (h t ht).1)⟩

theorem unique {p : ℝ → KAM.Planetary.Phase (3*2)}
    (hi : 0 ∈ Icc a b) (h : IsMovingSolutionOn ν μ (Icc a b) p) :
    MovingUniqueOn ν μ (Icc a b) p := by
  intro U w _ hc hU hw hs t ht
  obtain ⟨hW,hF,rel⟩ := moving_ode ν μ
  exact KAM.ODE.gen_uniqueness_inter hW hF (convex_iff_ordConnected.mp hc)
    ordConnected_Icc ⟨hU,hi⟩ ((rel _ _).mp hs) ((rel _ _).mp h) hw ht

end SJSUAnalysis.PlanarBridge
end
