/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Tests
public import SJSUFull.Replay.Length
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Input integers use one fixed-width lane per coefficient. The small
bias is subtracted in each lane. A bit mask checks all size bounds.
-/

public section
namespace SJSUWords
open SJSUReplay SJSUReplay.Radix

variable {w b n x : Nat}

theorem split_length (w n x y : Nat) : (split w n x y).length = n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [split,List.length_cons,ih]

theorem word (w b n : Nat) :
    repeatWord w b (n+1) = b + radix w*repeatWord w b n := by
  rw [repeatWord,Nat.shiftLeft_eq,Nat.mul_comm]
  rfl

theorem limit_lt (h : b ≤ w) : 2^(b+1)-1 < radix w := by
  have he : 2^(b+1) ≤ radix w :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ h)
  have := radix_pos w
  omega

theorem offset_lt (h : b ≤ w) : 2^b < radix w := by
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) h) (half_lt w)

theorem split_low (w x : Nat) {a : Nat} (ha : a < radix w) (q : Nat) :
    x &&& (a+radix w*q) =
      (x%radix w &&& a) + radix w*((x/radix w) &&& q) := by
  have eq := split_and (k := w+1) (Nat.mod_lt x (radix_pos w)) ha (x/radix w) q
  rw [show 2^(w+1) = radix w from rfl, Nat.mod_add_div] at eq
  exact eq

theorem peel (h : b ≤ w) (v : valid w b (n+1) x = true) :
    x%radix w < 2^(b+1) ∧ valid w b n (x/radix w) = true := by
  rw [valid,beq_iff_eq,limit,word,split_low _ _ (limit_lt h)] at v
  have hh : x%radix w &&& (2^(b+1)-1) ≤ 2^(b+1)-1 := Nat.and_le_right
  have hl := hh.trans_lt (limit_lt h)
  constructor
  · have eq := congrArg (· % radix w) v
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl] at eq
    rw [← eq]
    have : 0 < 2^(b+1) := by positivity
    omega
  rw [valid,beq_iff_eq,limit]
  have eq := congrArg (· / radix w) v
  rwa [Nat.add_mul_div_left _ _ (radix_pos w),Nat.div_eq_of_lt hl,Nat.zero_add] at eq

end SJSUWords
