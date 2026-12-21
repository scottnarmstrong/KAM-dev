/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Flags
import Mathlib.Tactic.Ring

/-! The packed absolute values and separation into even and odd lanes. -/

public section
namespace SJSUReplay.Radix

@[expose] def raw (w n : Nat) (p : Int) :=
  (digits w n p ^^^ mask w n p) + flags w n p

variable (w n : Nat) (p : Int)

theorem raw_succ :
    raw w (n+1) p = (digit w p).natAbs + half w + radix w * raw w n (shift w p) := by
  unfold raw
  erw [digits_succ,mask_succ,split_xor (offset_lt w p) (flag_bound w p),flags_succ,
    ← low_abs w p]
  unfold radix
  ring

theorem raw_high : bias w n ≤ raw w n p := by
  induction n generalizing p with
  | zero => rw [bias]; exact Nat.zero_le _
  | succ n ih =>
    rw [bias_succ,raw_succ]
    exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.mul_le_mul_left _ (ih _))

theorem absolute_zero : absolute w 0 p = 0 := by
  simp [absolute,unsigned,digits_zero,bias]

theorem absolute_succ : absolute w (n+1) p =
    (digit w p).natAbs + radix w * absolute w n (shift w p) := by
  change raw w (n+1) p - bias w (n+1) =
    (digit w p).natAbs + radix w * (raw w n (shift w p) - bias w n)
  rw [raw_succ,bias_succ,sub_parts (Nat.le_add_left _ _) (raw_high w n _),Nat.add_sub_cancel]

theorem absolute_one : absolute w 1 p = (digit w p).natAbs := by
  rw [absolute_succ,absolute_zero,Nat.mul_zero,Nat.add_zero]

theorem stripe_step :
    stripe w (n+2) = radix w - 1 + radix w * (0 + radix w * stripe w n) := by
  rw [stripe,Nat.shiftLeft_eq,mul_comm 2 (w+1),pow_mul,radix]
  ring

theorem base_mask (a : Nat) (ha : a < radix w) :
    a &&& (radix w - 1) = a := by
  unfold radix
  exact Nat.and_two_pow_sub_one_of_lt_two_pow ha

theorem even_digits (a b x : Nat) (ha : a < radix w) (hb : b < radix w) :
    even w (n+2) (a + radix w*(b+radix w*x)) = a + radix w^2 * even w n x := by
  unfold even
  have hr := radix_pos w
  have hm : radix w-1 < radix w := by omega
  rw [stripe_step]
  erw [split_and ha hm,split_and hb hr]
  rw [base_mask w a ha,Nat.and_zero]
  unfold radix
  ring


end SJSUReplay.Radix
