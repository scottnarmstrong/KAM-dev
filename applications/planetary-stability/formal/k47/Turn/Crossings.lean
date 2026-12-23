/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Turn.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Detecting every transverse crossing of the positive first axis
-/
@[expose] public section
noncomputable section
namespace K47N.Turn
open Set

variable {i : Fin 4} {x : ℝ → Point4} {a b c T : ℝ} {p q : Point4}

def Passage (x : ℝ → Point4) (t : ℝ) : Prop := 0 < (x t).x ∧ (x t).y = 0

def Crossings (x : ℝ → Point4) (a b : ℝ) (n : ℕ) : Prop :=
  (∀ t ∈ Icc a b, 0 < det (x t)) ∧
  ∃ D : Finset ℝ, D.card = n ∧
    (∀ t, t ∈ D ↔ t ∈ Icc a b ∧ Passage x t) ∧
    ∀ t ∈ D, t ∈ Ioo a b ∧ HasDerivAt (fun s ↦ (x s).y) (x t).v t ∧ 0 < (x t).v

theorem signs (h : Valid i p) (e : Accurate q p) :
    (q.y < 0 ↔ p.y < 0) ∧ (0 < q.y ↔ 0 < p.y) ∧ q.y ≠ 0 := by
  obtain ⟨l,r⟩ := abs_le.mp e.y
  rcases lt_abs.mp h.height with hi|lo
  · have a : 0 < p.y := by linarith
    have d : 0 < q.y := by linarith
    exact ⟨iff_of_false (not_lt.mpr d.le) (not_lt.mpr a.le),iff_of_true d a,d.ne'⟩
  · have a : p.y < 0 := by linarith
    have d : q.y < 0 := by linarith
    exact ⟨iff_of_true d a,iff_of_false (not_lt.mpr d.le) (not_lt.mpr a.le),d.ne⟩

namespace Step
variable (h : Step i x T a b p q)
include h

theorem front (f : 0.15 < p.x) {t : ℝ} (ht : t ∈ Icc a b) : 0 < (x t).x := by
  linarith only [f,(abs_le.mp (h.from_left ht).1).1]

theorem zone {t : ℝ} (ht : t ∈ Icc a b) (atRay : Passage x t) :
    0.15 < p.x ∧ gate i < p.v := by
  have inv := abs_le.mp (h.from_left ht).2
  obtain ⟨l,r⟩ := atRay
  rcases h.left.zones with s|s|s|s
  · linarith only [s,inv.1,r]
  · linarith only [s,inv.2,r]
  · linarith only [s,(abs_le.mp (h.from_left ht).1).2,l]
  · exact s

theorem y_cont : ContinuousOn (fun t ↦ (x t).y) (Icc a b) :=
  fun t ht ↦ ((h.smooth.dy t (h.inside ht)).mono h.inside).continuousWithinAt

theorem increasing (g : gate i < p.v) : StrictMonoOn (fun t ↦ (x t).y) (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) h.y_cont
    (fun t ht ↦ (h.smooth.dy t (h.inside (interior_subset ht))).mono
      (interior_subset.trans h.inside))
    (fun _ ht ↦ h.ascending g (interior_subset ht))

theorem inside_open {t : ℝ} (ht : t ∈ Icc a b) (ev : Passage x t) : t ∈ Ioo a b := by
  refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
  · intro eq
    exact (signs h.left h.start).2.2 (eq.symm ▸ ev.2)
  · intro eq
    exact (signs h.right h.stop).2.2 (eq ▸ ev.2)

theorem necessary {t : ℝ} (ht : t ∈ Icc a b) (ev : Passage x t) :
    0 < p.x ∧ p.y < 0 ∧ 0 < q.y := by
  obtain ⟨f,g⟩ := h.zone ht ev
  have inc := h.increasing g
  have k := h.inside_open ht ev
  refine ⟨by linarith only [f],(signs h.left h.start).1.mp ?_,(signs h.right h.stop).2.1.mp ?_⟩
  · exact (inc h.first ht k.1).trans_eq ev.2
  · exact ev.2.symm.trans_lt (inc ht h.last k.2)

theorem exactly : Crossings x a b (mark p q) := by
  classical
  refine ⟨fun _ ht ↦ h.positive ht,?_⟩
  unfold mark
  split
  next ok =>
    have l := (signs h.left h.start).1.mpr ok.2.1
    have r := (signs h.right h.stop).2.1.mpr ok.2.2
    have fg : 0.15 < p.x ∧ gate i < p.v := by
      rcases h.left.zones with z|z|z|z
      · linarith only [z,ok.2.1]
      · linarith only [z,(abs_le.mp (h.from_left h.last).2).2,r]
      · linarith only [z,ok.1]
      · exact z
    obtain ⟨t,ht,zero⟩ := intermediate_value_Icc h.ordered.le h.y_cont
      (show (0:ℝ) ∈ Icc (x a).y (x b).y from ⟨l.le,r.le⟩)
    have ev : Passage x t := ⟨h.front fg.1 ht,zero⟩
    have k := h.inside_open ht ev
    refine ⟨{t},Finset.card_singleton _,?_,?_⟩
    · intro s
      rw [Finset.mem_singleton]
      exact ⟨fun e ↦ e.symm ▸ And.intro ht ev,fun e ↦
        (h.increasing fg.2).injOn e.1 ht (e.2.2.trans ev.2.symm)⟩
    · intro s hs
      rw [Finset.mem_singleton] at hs
      subst s
      exact ⟨k,((h.smooth.dy t (h.inside ht)).mono h.inside).hasDerivAt
        (Icc_mem_nhds k.1 k.2),h.ascending fg.2 ht⟩
  next no =>
    refine ⟨∅,Finset.card_empty,?_,?_⟩
    · intro t
      exact iff_of_false (Finset.notMem_empty _) (fun e ↦ no (h.necessary e.1 e.2))
    · intro t ht
      exact (Finset.notMem_empty _ ht).elim

end Step

theorem Crossings.join {n m : ℕ} (left : Crossings x a b n) (right : Crossings x b c m)
    (hab : a ≤ b) (hbc : b ≤ c) : Crossings x a c (n+m) := by
  classical
  obtain ⟨p,L,cl,el,tl⟩ := left
  obtain ⟨q,R,cr,er,tr⟩ := right
  have dis : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun t hl hr ↦ ?_
    exact lt_asymm (tl t hl).1.2 (tr t hr).1.1
  refine ⟨?_,L ∪ R,by rw [Finset.card_union_of_disjoint dis,cl,cr],?_,?_⟩
  · intro t ht
    rcases le_total t b with l|r
    · exact p t ⟨ht.1,l⟩
    · exact q t ⟨r,ht.2⟩
  · intro t
    rw [Finset.mem_union,el,er]
    constructor
    · rintro (l|r)
      · exact ⟨⟨l.1.1,l.1.2.trans hbc⟩,l.2⟩
      · exact ⟨⟨hab.trans r.1.1,r.1.2⟩,r.2⟩
    · rintro ⟨ht,h⟩
      rcases le_total t b with l|r
      · exact .inl ⟨⟨ht.1,l⟩,h⟩
      · exact .inr ⟨⟨r,ht.2⟩,h⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with l|r
    · have h := tl t l
      exact ⟨⟨h.1.1,h.1.2.trans_le hbc⟩,h.2⟩
    · have h := tr t r
      exact ⟨⟨hab.trans_lt h.1.1,h.1.2⟩,h.2⟩

end K47N.Turn
end
end
