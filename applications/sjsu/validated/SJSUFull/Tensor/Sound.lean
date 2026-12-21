/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Path

/-! Soundness of each segment, including the two explicit endpoints. -/

public section
namespace SJSUQuadratic.Tensor.Limits
open SJSUTaylor SJSUReplay

variable {p : Limits} {a b : ByteArray} {x y i j n : Nat} {s t : Pin} {u : PointData}

theorem walk_sound (h : p.walk a b t j n x y u = true)
    (hu : p.good u = true) (ht : p.good t.data = true) (he : j = i+n) :
    p.Path i j u t.data := by
  induction n generalizing i x y u with
  | zero => simp [walk] at h
  | succ n ih =>
    rw [walk] at h
    split at h
    · rename_i d e _ _
      split at h
      · rename_i ok
        simp only [pass,Batched.interval_eq,Symmetric.long_eq,Bool.and_eq_true] at ok
        obtain ⟨⟨hs,hp⟩,hz⟩ := ok
        split at h
        next zero =>
          subst n j
          simp only [ends,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
          refine Step.single ⟨hu,ht,⟨d.poly,e,observe d.stop⟩,hp,?_,hs,h.2.1,hz⟩
          exact h.2.2.imp (congrArg observe) id
        next =>
          rw [Bool.and_eq_true] at h
          have hr : near (right e.z) (right e.z) = true := by
            simp [near,all12,all3,all2]
          have front : p.Step i u ⟨observe d.stop,right e.z⟩ :=
            ⟨hu,h.1,⟨d.poly,e,observe d.stop⟩,hp,Or.inl rfl,hs,hr,hz⟩
          exact front.single.append (ih h.2 h.1 (by omega))
      exact (Bool.false_ne_true h).elim
    exact (Bool.false_ne_true h).elim

theorem sound {rev : Bool} (h : p.check rev i n s t a b = true) :
    p.Segment rev i (i+n) s t := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨fun hi => h.1.2.resolve_left (by simp [hi]),walk_sound h.2 h.1.1.1 h.1.1.2 rfl⟩

end SJSUQuadratic.Tensor.Limits
