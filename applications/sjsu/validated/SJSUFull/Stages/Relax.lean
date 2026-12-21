/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Stages.Plans

/-!
Retain every segment already checked with the tighter limits. Only the
allowed frame and tensor norms grow. The proposed inverse, residuals,
time indices, input state and both endpoints stay fixed.
-/

public section
noncomputable section
namespace SJSUQuadratic.Stages
open Tensor SJSUReplay

private theorem all_two {f : SJSUReplay.Axis → Bool} (h : ∀ i, f i = true) : all2 f = true := by
  rw [all2,h,h]
  rfl

private theorem all_three {f : Body → Bool} (h : ∀ i, f i = true) : all3 f = true := by
  rw [all3,h,h,h]
  rfl

private theorem every {f : Slot → Bool} (h : ∀ i, f i = true) : all12 f = true :=
  all_two fun _ => all_three fun _ => all_two fun _ => h _

theorem increase {a b : ℕ} {u : Cell} (h : limited u a = true) (hle : a ≤ b) :
    limited u b = true :=
  every fun i => decide_eq_true ((of_decide_eq_true (all12_true h i)).trans hle)

variable {T i j : ℕ} {rev : Bool} {s t : Pin}

theorem point {v : PointData} (h : (tight T).good v = true) :
    (limits T).good v = true := by
  simp only [Limits.good,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1,h.1.2.trans (by norm_num [limits,tight])⟩,
    increase h.2 (by norm_num [limits,tight])⟩

theorem keep (h : (tight T).Segment rev i j s t) : (limits T).Segment rev i j s t := by
  obtain ⟨hp,x,hi,hj,step⟩ := h.tests
  refine ⟨h.origin,hp,x,hi,hj,?_⟩
  intro k hk he
  have g := step k hk he
  exact ⟨point g.first,point g.last,g.localTest⟩

theorem both (h : Both (tight T) i) : Both (limits T) i := by
  obtain ⟨_,_,_,_,p,q⟩ := h
  exact ⟨_,_,_,_,keep p,keep q⟩

end SJSUQuadratic.Stages
end
