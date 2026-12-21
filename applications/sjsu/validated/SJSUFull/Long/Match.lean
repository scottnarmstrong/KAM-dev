/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Orbit
import Mathlib.Tactic.NormNum

/-!
Glue the two chronological solutions at their common initial state. The
hypotheses refer only to the local arithmetic checks of each segment.
-/

public section
noncomputable section
namespace SJSULong.Shooting
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel
open SJSUAnalysis.Canonical SJSURational

theorem glueDirections {n : ℕ} {a b : ℕ → Vertex (Configuration 2)} {x₀ : State 2}
    (u : ForwardEnclosed (l^2) c x₀ (years n) n a)
    (v : ForwardEnclosed (l^2) c (flip x₀) (years n) n b) :
    Enclosed (l^2) c x₀ (years n) n a b := by
  obtain ⟨p,hp,dp,up,ap,bp⟩ := u
  obtain ⟨q,hq,dq,uq,aq,bq⟩ := v
  let left := fun t => flip (q (-t))
  have hl : left 0 = x₀ := by simp only [left,neg_zero,hq,SJSUAnalysis.flip_flip]
  have he : left 0 = p 0 := hl.trans hp.symm
  have ht := years_nonneg n
  refine ⟨glue 0 left p,(glue_left _ _ _ le_rfl).trans hl,
    dq.reverseFromZero.glue dp (neg_nonpos.mpr ht) ht he,?_,?_,?_⟩
  · intro y hy dy t hm
    rcases le_total t 0 with l | r
    · rw [glue_left _ _ _ l]
      have hv := uq _ (by simp only [neg_zero,hy]) (dy.restrict ht).reverseToZero
        (show -t ∈ Set.Icc 0 (years n) from ⟨neg_nonneg.mpr l,neg_le.mpr hm.1⟩)
      simpa only [left,neg_neg,SJSUAnalysis.flip_flip] using congrArg SJSUAnalysis.flip hv
    rw [glue_right he r]
    exact up y hy (dy.right (neg_nonpos.mpr ht)) ⟨r,hm.2⟩
  · intro t hm
    rcases le_total t 0 with l | r
    · rw [glue_left _ _ _ l]
      exact aq _ ⟨neg_nonneg.mpr l,neg_le.mpr hm.1⟩
    rw [glue_right he r]
    exact ap _ ⟨r,hm.2⟩
  intro k hk
  have h := years_nonneg k
  rw [glue_right he h,glue_left _ _ _ (neg_nonpos.mpr h)]
  simp only [left,neg_neg,flip_dist]
  exact ⟨bp k hk,bq k hk⟩

@[expose] def Sparse : Prop :=
  ∃ τ τ' : Trace 2, Segments Billion.epoch τ ∧ Segments (reversePoint Billion.epoch) τ'

theorem stability (h : Sparse) {x : State 2} (hx : ‖x-center‖ ≤ 1/10^31) :
    Stable (l^2) c x (-(years ticks)) (years ticks) Long.bands := by
  obtain ⟨τ,τ',p,q⟩ := h
  have b : ‖flip center-readPoint (reversePoint Billion.epoch)‖ ≤ 1/2^224 := by
    rw [reverse_read,flip_dist]
    exact Billion.accurate
  have d : ‖flip x-flip center‖ ≤ 1/10^31 := by rwa [flip_dist]
  have both := glueDirections (p.forward Billion.accurate hx) (q.forward b d)
  exact stable both (by decide) solar.physical (solar.sufficient Long.adequate) Long.finalAllowed
    (p.readings.nodes (by decide) solar.physical Long.bandsFit)
    (q.readings.nodes (by decide) solar.physical Long.bandsFit)

theorem sparse {z : Phase 2} (h : Sparse) (hx : ‖input l μ ν z-center‖ ≤ 1/10^31) :
    PlanarBridge.FourBody ν μ z (l*(-1000000000)) (l*1000000000) Long.bands
      PlanarBridge.longFloors := by
  simpa only [Result,show years ticks = 1000000000 by norm_num [years,ticks]]
    using result (by decide) (stability h hx)

theorem sparseExact (h : Sparse) :
    PlanarBridge.FourBody ν μ (fromPhysical l ν c center) (l*(-1000000000)) (l*1000000000)
      Long.bands PlanarBridge.longFloors := by
  apply sparse h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

end SJSULong.Shooting
end
