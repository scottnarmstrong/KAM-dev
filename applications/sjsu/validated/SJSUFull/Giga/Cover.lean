/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Giga.Span

/-!
Joining arbitrary successful ranges first needs only the Boolean tests.
This proof gives global indices to the quarter-year steps. Hence the
extra endpoint charges can occur at most once per 10,000 steps.
-/
public section
namespace SJSUReplay.Giga
open SJSUTaylor

variable {plan : Plan} {s : Tick} {u t : Vertex} {i n k : Nat} {rev : Bool} {x : Nat → Tick}

theorem cover_steps (h : follow plan t (n+1) s u = true)
    (hu : vertex plan u = true) (ht : vertex plan t = true) (hf : (i+n+1)%10000 = 0) :
    Covers plan i (i+n+1) u t := by
  induction n generalizing i s u with
  | zero =>
    rw [follow] at h
    split at h
    · contradiction
    next y v he =>
      obtain ⟨_,d,hd⟩ := advance_sound he
      exact Step.single ⟨hu,ht,d,v,hd,Or.inr ⟨hf,h⟩⟩
  | succ n ih =>
    rw [follow] at h
    split at h
    · contradiction
    next y v he =>
      obtain ⟨hv,d,hd⟩ := advance_sound he
      have left : Step plan i u v := ⟨hu,hv,d,v,hd,Or.inl rfl⟩
      have right := ih (i := i+1) h hv (by omega)
      rw [show i+(n+1)+1 = i+1+n+1 by omega]
      exact left.single.append right (by omega) (by omega)

theorem block_covers (h : block plan rev k (x k) (x (k+1)) = true) :
    Covers plan (10000*k) (10000*(k+1)) (observe (x k)) (observe (x (k+1))) := by
  simp only [block,Bool.and_eq_true] at h
  rw [Nat.mul_add,Nat.mul_one]
  exact cover_steps (n := 9999) h.2 h.1.1.1 h.1.1.2 (by omega)

theorem initial {y : Tick} (h : block plan rev 0 s y = true) :
    Ten.origin rev (observe s) = true := by
  simp only [block,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact h.1.2.resolve_left (by simp)

theorem combined (hn : 0 < n) (h : ∀ k, k < n → block plan rev k (x k) (x (k+1)) = true) :
    Covers plan 0 (10000*n) (observe (x 0)) (observe (x n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have last := block_covers (x := x) (h n (by omega))
    cases n with
    | zero => exact last
    | succ k =>
      apply (ih (by omega) (fun j hj => h j (by omega))).append last
      · omega
      omega

theorem passes_iff :
    passes plan rev x n = true ↔ ∀ k, k < n → block plan rev k (x k) (x (k+1)) = true := by
  simp only [passes,List.all_eq_true,List.mem_range]

theorem test_iff {y : Nat → Tick} :
    test plan x y n = true ↔ ((0 < n ∧ n ≤ plan.blocks) ∧
      (∀ k, k < n → block plan false k (x k) (x (k+1)) = true)) ∧
      (∀ k, k < n → block plan true k (y k) (y (k+1)) = true) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,passes_iff]

end SJSUReplay.Giga
