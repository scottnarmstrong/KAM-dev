/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Relax
public import SJSUFull.Bridge.FullSJSU
import Mathlib.Tactic.NormNum

/-!
The argument applies also to the inclined system, with the original
eighteen-dimensional frame and the corresponding matrix error bound.
-/

public section
noncomputable section
namespace SJSUShift.Spatial
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.SpatialModel SJSUAnalysis.Canonical
open SJSUAnalysis.SpatialRecords SpatialSummary SJSURational SJSURational.Spatial

theorem one {x : State 3} {v : ℕ → Vertex (Configuration 3)} {j : ℕ → PathData 3}
    {B C : ℕ → ℝ} {R Z : ℝ}
    (p : MeasuredPass (l^2) (ratios coeff) x 4000000 v j spatialTolerance
      B C 12000000 (2/10^32) (4/10^16) 2 (36/2^96) R (5/10^22) (1/2^160) Z)
    (vp : VertexReadings (l^2) c readings 4000000 v) :
    Patches (l^2) c x 1000000 400000 (1/10^22) bands := by
  have gr := gravitation
  rw [tolerance] at gr
  have reg := spatialRegime gr.gravity gr.exact
  have h := p.chain spatialAdmissible gr reg (by norm_num)
  have w := Sparse.relax (U := fun _ ↦ 2*(1/2^160)) (V := fun _ ↦ 36/2^96)
    h.control p.measured.Bmax p.measured.Cmax h.check le_rfl h.join
    Sparse.uniform_state Sparse.uniform_matrix
  have clear : Clear 4000000 (fun i ↦ (j i).jet (l^2) c) := by
    intro i hi t ht
    obtain ⟨_,hb⟩ := p.steps i hi
    exact (hb.edges.distance spatialAdmissible ht).apart reg.dim
  exact Sparse.patches w (by decide) (by decide) le_rfl Sparse.spatial clear p.initial
    solar.physical (solar.sufficient adequate) finalAllowed
    (vp.nodes (by decide) solar.physical bandsFit)

theorem both (h : Test) : Windows (l^2) c center 1000000 400000 (1/10^22) bands := by
  have core := SJSURational.Spatial.stability h (x₀ := center)
    (by rw [sub_self,norm_zero]; norm_num)
  obtain ⟨u,v,hp,hn⟩ := h
  obtain ⟨⟨_,_,_,p⟩,vp⟩ := captured hp accurate
  obtain ⟨⟨_,_,_,q⟩,vq⟩ := captured (x := flip center) hn (by
    rw [reverse_read,flip_dist]
    exact accurate)
  have pm := p.measured (empty := empty) (final := forwardSummary) (ρ := 5/10^22) rfl
    forwardReduction fitsForward (by norm_num) (by norm_num)
  have qm := q.measured (empty := empty) (final := backwardSummary) (ρ := 5/10^22) rfl
    backwardReduction fitsBackward (by norm_num) (by norm_num)
  exact windows (by simpa only [Nat.cast_ofNat] using core) (one pm vp) (one qm vq)

theorem family (h : Test) :
    ∃ x : ℝ → State 3, x 0 = center ∧ Follows (newton (l^2) c) x (-1000000) 1000000 ∧
      ∀ k, 400000 ≤ k → k ≤ 3600000 → ∀ z : Phase 3,
        (‖input l μ ν z - x (years k)‖ ≤ 1/10^22 ∨
         ‖input l μ ν z - x (-(years k))‖ ≤ 1/10^22) →
          SpatialBridge.FourBody ν μ z (l*(-100000)) (l*100000) bands millionFloors := by
  obtain ⟨x,ini,dx,_,_,coverage⟩ := both h
  refine ⟨x,ini,by simpa only [Nat.cast_ofNat] using dx,?_⟩
  intro k a b z hz
  have e := coverage k ⟨a,by omega⟩ (input l μ ν z)
  rw [show years 400000 = 100000 by norm_num [years]] at e
  exact SpatialBridge.reconstruct scaling spatialClearances
    (SpatialBridge.transfer scaling (by norm_num) (by norm_num) (e hz))

end SJSUShift.Spatial
end
