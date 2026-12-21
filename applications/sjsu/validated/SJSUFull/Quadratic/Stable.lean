/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Trace
public import SJSUFull.Analysis.Models

/-!
Glue two different frames and two different quadratic charts at the
same specified initial state. The backward data use reversed velocities.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords
open Set

theorem twoPasses {κ T : ℝ} {c : Fin 3 → ℝ} {x₀ : Phase} {box : Fin 3 → Band}
    (ht : 0 ≤ T) (hp : Stable κ c x₀ 0 T box) (hm : Stable κ c (flip x₀) 0 T box) :
    Stable κ c x₀ (-T) T box := by
  obtain ⟨p,hp₀,dp,up,bp⟩ := hp
  obtain ⟨m,hm₀,dm,um,bm⟩ := hm
  let l := fun s ↦ flip (m (-s))
  have hl : l 0 = x₀ := by simp only [l,neg_zero,hm₀,SJSUAnalysis.flip_flip]
  have join : l 0 = p 0 := hl.trans hp₀.symm
  refine ⟨glue 0 l p,(glue_left _ _ _ le_rfl).trans hl,
    dm.reverseFromZero.glue dp (neg_nonpos.mpr ht) ht join,?_,?_⟩
  · intro y hy dy t h
    rcases le_total t 0 with lt | gt
    · rw [glue_left _ _ _ lt]
      have hrev := (dy.restrict ht).reverseToZero
      have hval := um _ (by simp only [neg_zero,hy]) hrev
        (show -t ∈ Icc 0 T from ⟨neg_nonneg.mpr lt,neg_le.mpr h.1⟩)
      simpa only [l,neg_neg,SJSUAnalysis.flip_flip] using congrArg SJSUAnalysis.flip hval
    · rw [glue_right join gt]
      exact up y hy (dy.right (neg_nonpos.mpr ht)) ⟨gt,h.2⟩
  · intro t h
    rcases le_total t 0 with lt | gt
    · rw [glue_left _ _ _ lt]
      obtain ⟨sep,elements,radii⟩ := bm (-t) ⟨neg_nonneg.mpr lt,neg_le.mpr h.1⟩
      exact ⟨sep,elements.flip,radii⟩
    · rw [glue_right join gt]
      exact bp t ⟨gt,h.2⟩

namespace Planar
open PlanarModel

@[expose] def checks (a : Trace) :=
  a.Checked (l^2) c 4000000 (2/10^32) (2/10^16) (1/10^6) (2/2^160) (24/2^96) (288/2^54)

theorem million {a b : Trace} {x₀ : Phase} {r s : ℝ} (ha : checks a) (hb : checks b)
    (hi : a.Starts x₀ r) (hj : b.Starts (flip x₀) s) :
    Stable (l^2) c x₀ (-1000000) 1000000 bands := by
  rw [show (1000000:ℝ) = years 4000000 by norm_num [years]]
  exact twoPasses (years_nonneg _) (Trace.Checked.orbit ha (by decide) solar hi)
    (Trace.Checked.orbit hb (by decide) solar hj)

end Planar
end SJSUQuadratic
end
