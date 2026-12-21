/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Sound

/-!
Run the original Taylor proposal with the same endpoint rule as an
external hint. This also permits a short trial inside a block. All
propositions and arithmetic in this file are independent of any worker.
-/
public section
namespace SJSUCluster
open SJSUTaylor SJSUReplay SJSUFeed

abbrev Make := Tick → Bool → Jet × Tick

variable (r : Rules) (make : Make)

@[expose, noinline] def attempt (s : Tick) (u : Vertex) (retry : Bool) :=
  let (d,y) := make s retry
  (r.accept u ⟨d,y,0⟩).map fun v => (y,v)

@[expose] def advance (s : Tick) (u : Vertex) :=
  match attempt r make s u false with
  | none => attempt r make s u true
  | some a => some a

@[expose] def follow (t : Tick) (j : Nat) : Nat → Tick → Vertex → Bool
  | 0, _, _ => false
  | n+1, s, u =>
    match advance r make s u with
    | none => false
    | some (y,v) =>
      if n = 0 then decide (y = t) || decide (j%10000 = 0) && r.nearby v (observe t)
      else follow t j n y v

@[expose] def check (rev : Bool) (i n : Nat) (s t : Tick) :=
  let u := observe s
  r.vertex u && r.vertex (observe t) && (decide (i ≠ 0) || Ten.origin rev u) &&
    follow r make t (i+n) n s u

variable {r make} {s t : Tick} {u : Vertex} {i j n : Nat} {p : Tick × Vertex}

theorem attempt_sound {retry : Bool} (h : attempt r make s u retry = some p) :
    r.vertex p.2 = true ∧ observe p.1 = p.2 ∧ ∃ d, r.interval d u p.2 = true := by
  unfold attempt at h
  split at h
  next d y _ =>
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a,b,c⟩ := Rules.accepted hv
    exact ⟨a,c,d,b⟩

theorem advance_sound (h : advance r make s u = some p) :
    r.vertex p.2 = true ∧ observe p.1 = p.2 ∧ ∃ d, r.interval d u p.2 = true := by
  unfold advance at h
  split at h
  · exact attempt_sound h
  next _ he => exact attempt_sound (he.trans h)

theorem path (h : follow r make t j n s u = true) (hu : r.vertex u = true)
    (ht : r.vertex (observe t) = true) (he : j = i+n) :
    r.Path i j u (observe t) := by
  induction n generalizing i s u with
  | zero => simp [follow] at h
  | succ n ih =>
    rw [follow] at h
    split at h
    · contradiction
    next y v hp =>
      obtain ⟨hv,eq,d,pass⟩ := advance_sound hp
      split at h
      next zero =>
        subst n j
        refine Rules.Step.single ⟨hu,ht,d,v,pass,?_⟩
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
        exact h.imp (fun a => eq.symm.trans (congrArg observe a)) id
      next =>
        have front : r.Step i u v := ⟨hu,hv,d,_,pass,Or.inl rfl⟩
        exact front.single.append (ih h hv (by omega))

theorem sound {rev : Bool} (h : check r make rev i n s t = true) :
    r.Segment rev i (i+n) s t := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨fun hi => h.1.2.resolve_left (by simp [hi]),path h.2 h.1.1.1 h.1.1.2 rfl⟩

end SJSUCluster
