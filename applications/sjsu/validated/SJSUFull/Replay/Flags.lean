/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.LowMask
import Mathlib.Tactic.Ring

/-! All lane sign bits are read simultaneously. -/

public section
namespace SJSUReplay.Radix

@[expose] def negative (w n : Nat) (p : Int) :=
  bias w n - (digits w n p &&& bias w n)
@[expose] def flag (w : Nat) (p : Int) : Nat := if digit w p < 0 then 1 else 0
@[expose] def flags (w n : Nat) (p : Int) := negative w n p >>> w
@[expose] def mask (w n : Nat) (p : Int) := 2*negative w n p - flags w n p

variable (w n : Nat) (p : Int)

theorem low_sign :
    half w - (offset w p &&& half w) = half w * flag w p := by
  have ha := offset_cast w p
  have hb := offset_lt w p
  rw [twice] at hb
  unfold flag
  split
  · have h : offset w p < half w := by omega
    erw [low_and h,Nat.sub_zero,Nat.mul_one]
  · have h : offset w p - half w < half w := by omega
    have e : offset w p = half w + (offset w p-half w) := by omega
    erw [e,high_and h,Nat.sub_self,Nat.mul_zero]

theorem sub_parts {a b x y : Nat} (h : b ≤ a) (k : y ≤ x) (t : Nat) :
    (a+t*x)-(b+t*y) = (a-b) + t*(x-y) := by
  rw [Nat.mul_sub_left_distrib]
  have := Nat.mul_le_mul_left t k
  omega

theorem negative_succ :
    negative w (n+1) p = half w * flag w p + radix w * negative w n (shift w p) := by
  unfold negative
  erw [digits_succ,bias_succ,split_and (offset_lt w p) (half_lt w),
    sub_parts Nat.and_le_right Nat.and_le_right,low_sign]

theorem negative_eq : negative w n p = half w * flags w n p := by
  induction n generalizing p with
  | zero => simp [negative,flags,bias]
  | succ n ih =>
    have e := negative_succ w n p
    rw [ih] at e
    unfold flags at *
    rw [Nat.shiftRight_eq_div_pow,e]
    rw [show half w * flag w p + radix w * (half w * (negative w n (shift w p) >>> w)) =
        half w * (flag w p + radix w*(negative w n (shift w p) >>> w)) by ring]
    erw [Nat.mul_div_cancel_left _ (half_pos w)]

theorem flags_succ :
    flags w (n+1) p = flag w p + radix w * flags w n (shift w p) := by
  apply Nat.eq_of_mul_eq_mul_left (half_pos w)
  rw [← negative_eq,negative_succ,negative_eq w n]
  ring

theorem mask_eq : mask w n p = (radix w - 1) * flags w n p := by
  rw [mask,negative_eq,twice,Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]

theorem mask_succ :
    mask w (n+1) p = (radix w-1)*flag w p + radix w*mask w n (shift w p) := by
  rw [mask_eq,flags_succ,mask_eq]
  ring

theorem flag_bound : (radix w-1)*flag w p < radix w := by
  unfold flag
  have := radix_pos w
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem low_abs :
    (offset w p ^^^ ((radix w-1)*flag w p)) + flag w p =
      (digit w p).natAbs + half w := by
  have ha := offset_cast w p
  unfold flag
  split
  · erw [Nat.mul_one,complement (offset_lt w p),← radix,twice]
    omega
  · rw [Nat.mul_zero,Nat.xor_zero]
    omega

end SJSUReplay.Radix
