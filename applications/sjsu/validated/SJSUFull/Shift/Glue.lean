/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Start
public import SJSUFull.Analysis.ContinuousBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Join two physical half-orbits with opposite velocity conventions. -/

public section
noncomputable section
namespace SJSUShift
open Set SJSUAnalysis
variable {d : ℕ} {κ : ℝ} {c : Fin 3 → ℝ}

theorem glueDirections {n : ℕ} {a b : ℕ → Vertex (Configuration d)} {x₀ : State d}
    (u : ForwardEnclosed κ c x₀ (years n) n a)
    (v : ForwardEnclosed κ c (flip x₀) (years n) n b) :
    Enclosed κ c x₀ (years n) n a b := by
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

end SJSUShift
end
