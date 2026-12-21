/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Digits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A logarithmic number of masks suffices to widen every coefficient. -/

public section
namespace SJSUFast
open SJSUReplay.Radix

@[expose] def arrange (a b m x : Nat) :=
  let y := repack (2*a) (2*b) m x
  let hi := y &&& upper a b m
  y-hi + (hi <<< (b-a))

theorem carry {a b : Nat} (h : a ≤ b) (r s u v : Nat) (hv : v ≤ u) :
    r + 2^a*s + 2^(2*b)*u - (2^a*s + 2^(2*b)*v) +
      ((2^a*s + 2^(2*b)*v) <<< (b-a)) =
    r + 2^b*(s + 2^b*(u-v + (v <<< (b-a)))) := by
  have E : r + 2^a*s + 2^(2*b)*u - (2^a*s+2^(2*b)*v) =
      r + 2^(2*b)*(u-v) := by
    have := Nat.mul_le_mul_left (2^(2*b)) hv
    rw [Nat.mul_sub]
    omega
  have M : 2^a*s*2^(b-a) = 2^b*s := by
    rw [Nat.mul_right_comm,← pow_add,Nat.add_sub_of_le h]
  rw [E,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.add_mul,M,two_mul,pow_add]
  ring

theorem arrange_eq {a b : Nat} (h : a ≤ b) (hb : 0 < b) (m x : Nat) :
    arrange a b m x = repack a b (2*m) x := by
  induction m generalizing x with
  | zero => simp [arrange,repack]
  | succ m ih =>
    have t : x % 2^(2*a) < 2^(2*b) :=
      (Nat.mod_lt _ (by positivity)).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 h))
    have index : 2*(m+1) = 2*m+1+1 := by omega
    rw [index,repack,repack,Nat.div_div_eq_div_mul,
      show 2^a*2^a = 2^(2*a) by rw [two_mul,pow_add],← ih]
    simp only [arrange]
    rw [repack,upper_succ a b m hb,split_and t (lowMask_lt h),pair_mask,pair_mod]
    exact carry h _ _ _ _ Nat.and_le_left

theorem widen_eq {a b : Nat} (h : a ≤ b) (hb : 0 < b) (k x : Nat) :
    widen a b k x = repack a b (2^k) x := by
  induction k generalizing a b with
  | zero => simp [widen,repack]
  | succ k ih =>
    rw [widen,ih (Nat.mul_le_mul_left 2 h) (by omega),pow_succ',
      ← arrange_eq h hb]
    rfl

end SJSUFast
