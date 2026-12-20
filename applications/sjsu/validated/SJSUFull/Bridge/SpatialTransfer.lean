/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Bridge.SpatialField
public import SJSUFull.Analysis.Formula
public import KAM.Frozen.Planetary.Spatial.Defs.SpatialOscAxis
public import KAM.Frozen.Planetary.Spatial.Defs.SpatialOscEcc

/-!
Project statement with the frozen solution, uniqueness, osculating
axis and eccentricity, and the heliocentric radius.
-/
public section
noncomputable section
namespace SJSUAnalysis.SpatialBridge
open Set KAM.Planetary KAM.Planetary.Spatial
open SJSUAnalysis.Canonical SJSUAnalysis.Edge SJSUAnalysis.Orbital
variable {ν c : Fin 3 → ℝ} {μ l a b : ℝ} {z : State 3} {box : Fin 3 → Band}
variable {z₀ : KAM.Planetary.Phase (3*3)}

@[expose] def Elements (ν : Fin 3 → ℝ) (μ : ℝ) (box : Fin 3 → Band)
    (z : KAM.Planetary.Phase (3*3)) :=
  ∀ i, spatialOscAxis ν μ z i ∈ Icc (box i).lo (box i).hi ∧
    spatialOscEcc ν μ z i ∈ Icc (box i).emin (box i).emax ∧
    spaceLength (bodyVector3 (n := 3) z.1 i) ∈ Icc (box i).peri (box i).apo

theorem observables (h : Scaling l μ ν c) (hz : Apart z.1 2 1)
    (hb : CanonicalBounds μ ν box z) : Elements ν μ box (pack z) := by
  intro i
  have hh := (hb i).1
  have hq : 0 < len (z.1 i) := lt_of_lt_of_le (by norm_num)
    ((hz.1 i).trans (norm_le_len _))
  have hg := parameter_pos h i
  have eq : blocks (pack z).1 = z.1 := blocks_flatten _
  have ep : blocks (pack z).2 = z.2 := blocks_flatten _
  constructor
  · change -(1+μ*ν i)/(2*(sqLen (speed μ ν (blocks (pack z).2) i)/2 -
      (1+μ*ν i)/len (blocks (pack z).1 i))) ∈ _
    rw [eq,ep,axis_osc hg hq hh.pos]
    exact hh.axis
  constructor
  · have he : spatialOscEccVector ν μ (pack z) i = eccVec (1+μ*ν i) (z.1 i) (speed μ ν z.2 i) := by
      change (1/(1+μ*ν i)) •
        ((sqLen (speed μ ν (blocks (pack z).2) i) - (1+μ*ν i)/len (blocks (pack z).1 i)) •
          blocks (pack z).1 i - dot (blocks (pack z).1 i) (speed μ ν (blocks (pack z).2) i) •
          speed μ ν (blocks (pack z).2) i) = _
      rw [eq,ep,ecc_osc hg hq]
    rw [spatialOscEcc,he]
    exact hh.ecc
  · change len (blocks (pack z).1 i) ∈ _
    rw [eq]
    exact (hb i).2

@[expose] def ProjectResult (ν : Fin 3 → ℝ) (μ : ℝ) (z₀ : KAM.Planetary.Phase (3*3))
    (a b : ℝ) (box : Fin 3 → Band) : Prop :=
  ∃ z, z 0 = z₀ ∧ IsSpatialMovingSolutionOn ν μ (Icc a b) z ∧
    SpatialMovingUniqueOn ν μ (Icc a b) z ∧
    ∀ t ∈ Icc a b, Elements ν μ box (z t)

/-- The only initial condition is on the physical image of the specified
canonical point. The time interval is expressed in the project's units. -/
theorem transfer (h : Scaling l μ ν c)
    (hab : a < b) (hi : 0 ∈ Icc a b)
    (hx : Stable (l^2) c (input l μ ν z₀) a b box) :
    ProjectResult ν μ z₀ (l*a) (l*b) box := by
  obtain ⟨z,ini,dz⟩ := h.trajectory hab hi hx
  have sol := solution (p := z) (ν := ν) (μ := μ) (a := l*a) (b := l*b)
    fun t ht ↦ ⟨(dz t ht).1,(dz t ht).2.1⟩
  have h0 : 0 ∈ Icc (l*a) (l*b) :=
    ⟨mul_nonpos_of_nonneg_of_nonpos h.time.le hi.1,mul_nonneg h.time.le hi.2⟩
  exact ⟨fun t ↦ pack (z t), (congrArg pack ini).trans (pack_unpack _),sol,unique h0 sol,
    fun t ht ↦ observables h (dz t ht).1 (dz t ht).2.2⟩

end SJSUAnalysis.SpatialBridge
end
