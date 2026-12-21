/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Family
public import SJSUFull.Polynomial.PackedRecords
import Mathlib.Tactic.NormNum

/-!
Physical radius 2/10^22 near every selected vertex of the true planar
orbit. This version uses the original uniform endpoint checks.
-/

public section
noncomputable section
namespace SJSUShift.Planar
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarRecords PlanarSummary SJSUPacked

theorem range : SJSUShift.Range 1000000 400000 (1000000:ℝ)⁻¹
    (2/10^32) (2/10^16) (2*(1/2^160)) (24/2^96) := by
  refine ⟨SJSUShear.Scale.inv (by decide),?_,by decide,by decide⟩
  constructor <;> constructor <;> norm_num

theorem both (h : FullTest) : Family 1000000 400000 (2/10^22) := by
  have core := physicalMillion h (x₀ := center) (by rw [sub_self,norm_zero]; norm_num)
  obtain ⟨u,v,hp,hn⟩ := h
  have eq : (seen u 0).center = stored := by
    change readPoint (u.vertex 0).z 160 = _
    rw [hp.start,Epoch.initialState]
  have eq' : (seen v 0).center = flip stored := by
    change readPoint (v.vertex 0).z 160 = _
    rw [hn.start,reverse_read,Epoch.initialState]
  obtain ⟨j,B,C,hj⟩ := hp.evidence
  obtain ⟨j',B',C',hj'⟩ := hn.evidence
  have fp : Evidence forwardRows forwardSummary (l^2) m center (seen u) :=
    ⟨j,B,C,{ hj with initial := by rw [eq]; exact PlanarModel.initial }⟩
  have fn : Evidence backwardRows backwardSummary (l^2) m (flip center) (seen v) :=
    ⟨j',B',C',{ hj' with initial := by rw [eq',flip_dist]; exact PlanarModel.initial }⟩
  obtain ⟨_,_,_,p⟩ := fp
  obtain ⟨_,_,_,q⟩ := fn
  have pm := p.measured (empty := empty) (final := forwardSummary) (ρ := 1/10^21) rfl
    forwardReduction fitsForward (by norm_num) (by norm_num)
  have qm := q.measured (empty := empty) (final := backwardSummary) (ρ := 1/10^21) rfl
    backwardReduction fitsBackward (by norm_num) (by norm_num)
  have reg := planarRegime masses.gravity masses.exact
  apply family (s := (1000000:ℝ)⁻¹) (by decide) (by norm_num [physical])
  apply windows (by simpa only [Nat.cast_ofNat] using core)
  · exact patches pm (by norm_num [limit]) (by norm_num) (by norm_num) planarAdmissible
      masses reg range (by decide) solar adequate finalAllowed
      (hp.observe.nodes (by decide) solar.physical bandsFit)
  · exact patches qm (by norm_num [limit]) (by norm_num) (by norm_num) planarAdmissible
      masses reg range (by decide) solar adequate finalAllowed
      (hn.observe.nodes (by decide) solar.physical bandsFit)

end SJSUShift.Planar
end
