/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Stages.Window
import Mathlib.Tactic.NormNum

/-!
Concatenate scalar schedules at a multiple of 10,000 ticks. This preserves
the exact index of every larger first-order join allowance.
-/

public section
noncomputable section
namespace SJSUQuadratic.Stages
open SJSUReplay Long

theorem same_fee {m : ℕ} (hm : m%10000 = 0) (k : ℕ) (u : ℝ) :
    fee (m+k) u = fee k u := by
  have h : (m+k+1)%10000 = (k+1)%10000 := by
    rw [add_assoc,Nat.add_mod,hm,Nat.zero_add,Nat.mod_mod]
  simp only [fee,h]

variable {d : Design} {m n : ℕ} {s t u : ℝ}
variable {r R v V : ℕ → ℝ}

@[expose] def join (m : ℕ) (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < m then x i else y (i-m)

theorem left {i : ℕ} (h : r m = v 0) (hi : i ≤ m) : join m r v i = r i := by
  rcases hi.eq_or_lt with he|hl
  · subst i
    simp [join,h]
  exact ite_eq_left hl

theorem right (i : ℕ) : join m r v (m+i) = v i := by
  simp [join]

theorem Schedule.append (a : Schedule d m s t r R) (b : Schedule d n t u v V)
    (hm : m%10000 = 0) : Schedule d (m+n) s u (join m r v) (join m R V) := by
  have meet : r m = v 0 := a.stop.trans b.start.symm
  refine ⟨(left meet (Nat.zero_le _)).trans a.start,(right n).trans b.stop,?_,?_,?_⟩
  · intro i hi
    by_cases h : i < m
    · rw [left meet h.le]
      exact a.vertex i h.le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [right]
    exact b.vertex j (by omega)
  · intro i hi
    by_cases h : i < m
    · rw [show join m R V i = R i from ite_eq_left h]
      exact a.position i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [right]
    exact b.position j (by omega)
  intro i hi
  by_cases h : i < m
  · rw [left meet h.le,left meet (Nat.succ_le_of_lt h),show join m R V i = R i from ite_eq_left h]
    exact a.step i h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [right,right,add_assoc,right]
  have e := b.step j (by omega)
  simpa only [Giga.U,Giga.V,same_fee hm] using e

theorem Covers.append (a : Covers d m s t) (b : Covers d n t u) (hm : m%10000 = 0) :
    Covers d (m+n) s u := by
  obtain ⟨_,_,p⟩ := a
  obtain ⟨_,_,q⟩ := b
  exact ⟨_,_,p.append q hm⟩

end SJSUQuadratic.Stages
end
