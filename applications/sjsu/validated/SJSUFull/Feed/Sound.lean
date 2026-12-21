/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Join

/-! Each successful check gives a path on precisely its stated indices. -/

public section
namespace SJSUFeed.Rules
open SJSUTaylor SJSUReplay

variable {r : Rules} {b : ByteArray} {off i j n : Nat} {s t : Tick} {u v : Vertex}

theorem accepted {d : Sample} (h : r.accept u d = some v) :
    r.vertex v = true ∧ r.interval d.poly u v = true ∧ observe d.stop = v := by
  unfold accept at h
  dsimp only at h
  split at h
  next g =>
    obtain rfl := Option.some.inj h
    exact ⟨(Bool.and_eq_true_iff.mp g).1,(Bool.and_eq_true_iff.mp g).2,rfl⟩
  contradiction

theorem walk_sound (h : r.walk b t j n off u = true)
    (hu : r.vertex u = true) (ht : r.vertex (observe t) = true) (he : j = i+n) :
    r.Path i j u (observe t) := by
  induction n generalizing i off u with
  | zero => simp [walk] at h
  | succ n ih =>
    rw [walk] at h
    split at h
    · contradiction
    next d _ =>
      split at h
      · contradiction
      next y hy =>
        obtain ⟨hv,pass,rfl⟩ := accepted hy
        split at h
        next zero =>
          subst n j
          refine Step.single ⟨hu,ht,d.poly,observe d.stop,pass,?_⟩
          simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
          exact h.2.imp (congrArg observe) id
        next =>
          have front : r.Step i u (observe d.stop) := ⟨hu,hv,d.poly,_,pass,Or.inl rfl⟩
          exact front.single.append (ih h hv (by omega))

theorem sound {rev : Bool} (h : r.check rev i n s t b = true) :
    r.Segment rev i (i+n) s t := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨fun hi => h.1.2.resolve_left (by simp [hi]),walk_sound h.2 h.1.1.1 h.1.1.2 rfl⟩

end SJSUFeed.Rules
