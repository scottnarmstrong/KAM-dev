/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Tests
public import SJSUFull.Replay.LowMask
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Select the upper half of the short digit pair in every long digit pair.
The high part must be shifted farther to make room between the digits.
-/

public section
namespace SJSUFast
open SJSUWords SJSUReplay.Radix

@[expose] def repack (a b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, x => x % 2^a + 2^b*repack a b m (x / 2^a)

theorem progression (b n : Nat) (hb : 0 < b) :
    copies b (b*n) = SJSUPacked.columns (2^b) n := by
  cases n with
  | zero => simp [copies,SJSUPacked.columns]
  | succ n =>
    rw [← SJSUPacked.ones_columns (show 1 < 2^b from Nat.one_lt_two_pow hb.ne')]
    rw [copies,SJSUPacked.ones,pow_mul]

@[expose] def lowMask (a : Nat) := 2^a*(2^a-1)

theorem upper_succ (a b m : Nat) (hb : 0 < b) :
    upper a b (m+1) = lowMask a + 2^(2*b)*upper a b m := by
  unfold upper lowMask
  rw [progression _ _ (by omega),progression _ _ (by omega),
    SJSUPacked.columns,Nat.shiftLeft_eq]
  ring

theorem pair_mod (x a : Nat) :
    x % 2^(2*a) = x % 2^a + 2^a*(x/2^a % 2^a) := by
  have E := Nat.mod_add_div x (2^a)
  rw [← Nat.mod_add_div (x/2^a) (2^a),Nat.mul_add,← Nat.mul_assoc,Nat.div_div_eq_div_mul] at E
  have F := Nat.mod_add_div x (2^a*2^a)
  rw [two_mul,pow_add]
  omega

theorem pair_mask (x a : Nat) :
    (x % 2^(2*a)) &&& lowMask a = 2^a*(x/2^a % 2^a) := by
  have h : 0 < 2^a := by positivity
  have H := split_and (k := a) (Nat.mod_lt x h) (show 0 < 2^a from h)
    (x/2^a % 2^a) (2^a-1)
  rw [Nat.zero_add,Nat.and_zero,Nat.and_two_pow_sub_one_of_lt_two_pow
    (Nat.mod_lt _ h),Nat.zero_add] at H
  rwa [pair_mod, lowMask]

theorem lowMask_lt {a b : Nat} (h : a ≤ b) : lowMask a < 2^(2*b) := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 h))
  rw [two_mul,pow_add,lowMask]
  have hp : 0 < 2^a := by positivity
  exact Nat.mul_lt_mul_of_pos_left (by omega) hp

end SJSUFast
