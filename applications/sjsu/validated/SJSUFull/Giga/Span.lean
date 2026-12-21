/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Giga.Run

/-! Extract successful polynomial tests, including the last endpoint of a block. -/

public section
namespace SJSUReplay.Giga
open SJSUTaylor

variable {plan : Plan} {s : Tick} {u v t : Vertex} {retry : Bool} {n i j k : Nat}

theorem attempt_sound {p : Tick × Vertex} (h : attempt plan s u retry = some p) :
    vertex plan p.2 = true ∧ ∃ d, interval d u p.2 = true := by
  unfold attempt at h
  split at h
  next d y _ =>
    dsimp only at h
    split at h
    next hpass =>
      obtain rfl := Option.some.inj h
      have hh := Bool.and_eq_true_iff.mp hpass
      exact ⟨hh.1,d,hh.2⟩
    contradiction

theorem advance_sound {p : Tick × Vertex} (h : advanceOne plan s u = some p) :
    vertex plan p.2 = true ∧ ∃ d, interval d u p.2 = true := by
  unfold advanceOne at h
  split at h
  · exact attempt_sound h
  next q e => exact attempt_sound (e.trans h)

structure Step (plan : Plan) (i : Nat) (u v : Vertex) : Prop where
  left : vertex plan u = true
  right : vertex plan v = true
  localTest : ∃ d w, interval d u w = true ∧
    (w = v ∨ ((i+1)%10000 = 0 ∧ nearby w v = true))

@[expose] def Covers (plan : Plan) (i j : Nat) (u v : Vertex) : Prop :=
  ∃ x : Nat → Vertex, x i = u ∧ x j = v ∧
    ∀ k, i ≤ k → k < j → Step plan k (x k) (x (k+1))

theorem Step.single (h : Step plan i u v) : Covers plan i (i+1) u v := by
  refine ⟨fun k => if k = i then u else v,ite_eq_left rfl,ite_eq_right (by omega),?_⟩
  intro k hk hk'
  obtain rfl : k = i := by omega
  simpa only [ite_true,ite_eq_left rfl,ite_eq_right (Nat.succ_ne_self k)] using h

theorem Covers.append (h : Covers plan i j u v) (g : Covers plan j k v t)
    (hij : i ≤ j) (hjk : j ≤ k) : Covers plan i k u t := by
  obtain ⟨x,hi,hx,h1⟩ := h
  obtain ⟨y,hy,hk,h2⟩ := g
  let z := fun a => if a ≤ j then x a else y a
  have l (a : Nat) (ha : a ≤ j) : z a = x a := ite_eq_left ha
  have r (a : Nat) (ha : j ≤ a) : z a = y a := by
    rcases Nat.eq_or_lt_of_le ha with he | he
    · subst a
      rw [l _ (Nat.le_refl j),hx,hy]
    exact ite_eq_right (Nat.not_le_of_lt he)
  refine ⟨z,(l i hij).trans hi,(r k hjk).trans hk,?_⟩
  intro a ha hb
  by_cases e : a < j
  · rw [l a (by omega),l (a+1) (by omega)]
    exact h1 _ ha e
  rw [r a (by omega),r (a+1) (by omega)]
  exact h2 _ (by omega) hb

end SJSUReplay.Giga
