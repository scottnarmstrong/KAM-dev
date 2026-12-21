/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.RestartOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! From the restarted coordinate calculations to physical orbits and element bands. -/

public section
noncomputable section
namespace SJSUReplay.Restarted
open Set (Icc)
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.Orbital SJSUPacked
variable {a b : Series} {n i : Nat} {rev : Bool}
variable {x₀ : Phase} {x : ℝ → Phase}

theorem apart (h : Restarted a rev n) (hp : 0 < n) (hn : n ≤ 4000000)
    (h₀ : Inside (value a 0) x₀ (radius a rev 0))
    (hx : x 0 = x₀) (dx : Follows (newton (l^2) c) x 0 (years n)) :
    ∀ t ∈ Icc 0 (years n), Apart (x t).1 2 1 := by
  intro t ht
  obtain ⟨k,hk,s,hs,rfl⟩ := locate hp ht
  obtain ⟨_,hb⟩ := (h.steps k hk).valid
  obtain ⟨w,hw,init⟩ := h.atTime hn h₀ hk.le hx (dx.restrict (years_mono hk.le))
  rw [(h.join hk).start,(h.join hk).initial] at init
  have ds := dx.restrict (years_mono (show k+1 ≤ n from hk))
  rw [years_succ] at ds
  have hz := (h.check hk).displacement (ds.last (years_nonneg k))
  rw [init] at hz
  have pos := (h.check hk).position hw (h.small hn hk) hz hs
  apply (hb.edges.distance planarAdmissible hs).apart (by decide) |>.of_near
  apply le_trans pos
  unfold ell
  linarith only [h.bound hn hk.le]

theorem forward (h : Restarted a rev n) (hp : 0 < n) (hn : n ≤ 4000000)
    (h₀ : Inside (value a 0) x₀ (radius a rev 0)) :
    ForwardEnclosed (l^2) c x₀ (years n) n (value a) := by
  obtain ⟨p,hp₀,dp⟩ := h.solve hn h₀ le_rfl
  refine ⟨p,hp₀,dp,fun _ hy dy => h.unique hn h₀ le_rfl hp₀ dp hy dy,
    h.apart hp hn h₀ hp₀ dp,?_⟩
  intro k hk
  have hi := h.atTime hn h₀ hk hp₀ (dp.restrict (years_mono hk))
  exact ((h.controlled hk).enclose hi).trans (h.bound hn hk)

theorem both (u : ForwardEnclosed (l^2) c x₀ (years n) n (value a))
    (v : ForwardEnclosed (l^2) c (flip x₀) (years n) n (value b)) :
    Enclosed (l^2) c x₀ (years n) n (value a) (value b) := by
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
        (show -t ∈ Icc 0 (years n) from ⟨neg_nonneg.mpr l,neg_le.mpr hm.1⟩)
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

theorem readingsAt (h : Restarted a rev n) :
    VertexReadings (l^2) c readings n (value a) :=
  Observed.readings fun _ hi k => ⟨_,(h.node hi).obs k⟩

theorem stability (p : Restarted a false n) (q : Restarted b true n)
    (hp : 0 < n) (hn : n ≤ 4000000) (hx : ‖x₀-center‖ ≤ 1/10^21) :
    Stable (l^2) c x₀ (-(years n)) (years n) bands := by
  have u := p.forward hp hn (p.inside hn (by
    rw [p.entry,show initial false = Epoch.beginning.z from epoch_eq,Epoch.initialState]
    exact SJSUAnalysis.PlanarModel.initial) hx)
  have hy : ‖flip x₀ - flip center‖ ≤ 1/10^21 := by rw [flip_dist]; exact hx
  have v := q.forward hp hn (q.inside hn (by
    rw [q.entry,initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact SJSUAnalysis.PlanarModel.initial) hy)
  exact stable (both u v) hp PlanarModel.solar.physical (PlanarModel.solar.sufficient adequate)
    finalAllowed (p.readingsAt.nodes (by decide) PlanarModel.solar.physical bandsFit)
    (q.readingsAt.nodes (by decide) PlanarModel.solar.physical bandsFit)

end SJSUReplay.Restarted
end
