/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Digit
import Mathlib.Tactic.Positivity

/-! Splitting the bitwise operations and recognizing the sign bit. -/

public section
namespace SJSUReplay.Radix

variable {a b k : Nat}

theorem split_and (ha : a < 2^k) (hb : b < 2^k) (x y : Nat) :
    (a + 2^k*x) &&& (b + 2^k*y) = (a &&& b) + 2^k*(x &&& y) := by
  let z := (a+2^k*x) &&& (b+2^k*y)
  have dz : z/2^k = x &&& y := by
    unfold z
    rw [Nat.and_div_two_pow,
      Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.zero_add,Nat.zero_add]
  have rz : z%2^k = a &&& b := by
    unfold z
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  exact (Nat.mod_add_div z (2^k)).symm.trans (by rw [dz,rz])

theorem split_xor (ha : a < 2^k) (hb : b < 2^k) (x y : Nat) :
    (a + 2^k*x) ^^^ (b + 2^k*y) = (a ^^^ b) + 2^k*(x ^^^ y) := by
  let z := (a+2^k*x) ^^^ (b+2^k*y)
  have dz : z/2^k = x ^^^ y := by
    unfold z
    rw [Nat.xor_div_two_pow,Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,
      Nat.zero_add,Nat.zero_add]
  have rz : z%2^k = a ^^^ b := by
    unfold z
    rw [Nat.xor_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  exact (Nat.mod_add_div z (2^k)).symm.trans (by rw [dz,rz])

theorem low_and (ha : a < 2^k) : a &&& 2^k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : k = i
  · subst i
    simp [Nat.testBit_eq_false_of_lt ha]
  simp [Nat.testBit_two_pow_of_ne e]

theorem high_and (ha : a < 2^k) : (2^k + a) &&& 2^k = 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : k = i
  · subst i
    rw [Nat.testBit_and,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt ha]
    rfl
  simp [Nat.testBit_two_pow_of_ne e]

theorem complement (ha : a < 2^k) : a ^^^ (2^k-1) = 2^k-(a+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_succ ha]
  by_cases h : i < k
  · simp [h]
  have e := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt h))
  simp [h,Nat.testBit_eq_false_of_lt e]

end SJSUReplay.Radix
