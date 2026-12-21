/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Links.Caps

/-!
Expose only the exterior vertices of a proved interval of blocks.
Two intervals can be joined when both the index and the entire vertex agree.
-/

public section
noncomputable section
namespace SJSULinks
open SJSUReplay SJSUReplace

structure Cover (rev : Bool) (i j : Nat) (u v : Vertex) : Prop where
  positive : i < j
  route : ∃ a : Nat → Vertex, Range rev a i j ∧ a i = u ∧ a j = v

variable {rev : Bool} {i j k : Nat} {u w v : Vertex}

theorem one (h : Block rev i u v) : Cover rev i (i+1) u v := by
  let a := fun k : Nat => if k = i then u else v
  have ha : a i = u := ite_eq_left rfl
  have hb : a (i+1) = v := ite_eq_right (by omega)
  exact ⟨by omega,a,single (by rwa [ha,hb]),ha,hb⟩

theorem Cover.append (h : Cover rev i j u w) (g : Cover rev j k w v) : Cover rev i k u v := by
  obtain ⟨ij,a,first,ai,aj⟩ := h
  obtain ⟨jk,b,last,bj,bk⟩ := g
  let c := fun t => if t < j then a t else b t
  have left (t : Nat) (ht : t ≤ j) : a t = c t := by
    rcases ht.eq_or_lt with rfl|e
    · simp [c,aj,bj]
    exact (ite_eq_left e).symm
  have right (t : Nat) (ht : j ≤ t) : b t = c t :=
    (ite_eq_right (not_lt.mpr ht)).symm
  exact ⟨ij.trans jk,c,(first.change fun t _ ht => left t ht).append
    (last.change fun t ht _ => right t ht),(left _ ij.le).symm.trans ai,
    (right _ jk.le).symm.trans bk⟩

theorem both {a b : Vertex} (h : Cover false 0 i u v) (g : Cover true 0 i a b) :
    ∃ x y, Both x y i := by
  obtain ⟨x,p,_,_⟩ := h.route
  obtain ⟨y,q,_,_⟩ := g.route
  exact ⟨x,y,p,q⟩

end SJSULinks
end
