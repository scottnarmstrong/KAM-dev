/-
Copyright (c) 2026. All rights reserved.
-/
module
public import BookFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From rounded extrema to distances in the ten-body problem

One billionth of an AU in the distance inequalities covers the
tracking error for every date in every accepted step.
-/

@[expose] public section
noncomputable section
namespace SS9.Log
open Coeff Edge Set

namespace Ranges
variable (d : Ranges)

def left (k : ℕ) : ℝ := (d.lo k:ℝ) / 10^6
def right (k : ℕ) : ℝ := (d.hi k:ℝ) / 10^6

structure Inner (k : ℕ) (v : Vec 3) : Prop where
  lower : d.left k + 1/10^9 ≤ len v
  upper : len v ≤ d.right k - 1/10^9

structure During (q : Configuration 3) : Prop where
  solar : ∀ i, d.left i.val < len (q i) ∧ len (q i) < d.right i.val
  pair : ∀ i j, i ≠ j → d.left (pairIndex i j) < len (q i - q j) ∧
    len (q i - q j) < d.right (pairIndex i j)

variable {d} {p q : Band} {k : ℕ}

theorem floors (h : d.check p = true) (order : q.Within p) (hk : k < 45) :
    (d.left k + 1/10^9)^2 + 1/2^48 ≤ (digit word q.sqLo k:ℝ)/2^48 ∧
    0 ≤ d.right k - 1/10^9 ∧
    ((digit word q.sqHi k:ℝ)+2)/2^48 ≤ (d.right k-1/10^9)^2 := by
  have H : d.valid p k = true := every_at h k hk
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨lo,ord⟩,l⟩,u⟩ := H
  obtain ⟨s,_,t⟩ := order.squares k hk
  have D : 1 ≤ d.hi k * 1000 := by omega
  have l' := (Nat.cast_le (α := ℝ)).mpr (l.trans (Nat.mul_le_mul_right _ s))
  have u' := (Nat.cast_le (α := ℝ)).mpr
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_right t 2)).trans u)
  have D' := (Nat.cast_le (α := ℝ)).mpr D
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub D] at u'
  push_cast at D' l' u'
  unfold left right
  exact ⟨by linarith only [l'],by linarith only [D'],by linarith only [u']⟩

theorem inner {w : ℚ} {x : Line 3} {t : ℝ} (h : d.check p = true)
    (order : q.Within p) (hk : k < 45) (v : SquareTest q k w x) (ht : t ∈ Icc 0 (w:ℝ)) :
    d.Inner k (atLine x t) := by
  obtain ⟨l,pos,u⟩ := floors h order hk
  have lo := (Rat.cast_le (K := ℝ)).mpr v.lower
  have hi := (Rat.cast_le (K := ℝ)).mpr v.upper
  push_cast at lo hi
  constructor
  · apply le_of_sq_le_sq _ (len_nonneg _)
    rw [len_sq,← value_square]
    exact le_trans (by linarith only [l,lo]) (lower_le (square x) ht)
  · apply le_of_sq_le_sq _ pos
    rw [len_sq,← value_square]
    exact (le_abs_self _).trans ((size_bound _ ht).trans (hi.trans u))

theorem Inner.near {v w : Vec 3} (v' : d.Inner k v) (near : ‖w-v‖ ≤ 2/10^17) :
    d.left k < len w ∧ len w < d.right k := by
  have lo := sublower (by decide : 3 ≤ 3) v (w-v)
  have hi := triangle v (w-v)
  rw [add_sub_cancel] at lo hi
  have a := len_le_norm (by decide : 3 ≤ 3) (w-v)
  exact ⟨by linarith only [v'.lower,lo,near],by linarith only [v'.upper,hi,near,a]⟩

end Ranges

end SS9.Log
end
end
