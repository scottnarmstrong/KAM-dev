/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Radix
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Digit expansion of the integer biased once in each lane. -/

public section
namespace SJSUReplay.Radix

variable (w n : Nat) (p : Int)

theorem half_pos : 0 < half w := by unfold half; positivity
theorem radix_pos : 0 < radix w := by unfold radix; positivity
theorem twice : radix w = 2*half w := by unfold radix half; rw [pow_succ',Nat.mul_comm]
theorem half_lt : half w < radix w := by rw [twice]; have := half_pos w; omega

theorem bias_succ : bias w (n+1) = half w + radix w * bias w n := by
  rw [bias,Nat.shiftLeft_eq,Nat.mul_comm]
  rfl

theorem cast_pos : 0 < (radix w : Int) := by exact_mod_cast radix_pos w

theorem value :
    digit w p + (half w : Int) = (p + (half w : Int)) % (radix w : Int) := by
  rw [digit, shift, Int.emod_def]
  ring

@[expose] def offset (w : Nat) (p : Int) := (digit w p + (half w : Int)).toNat

theorem value_nonneg : 0 ≤ digit w p + (half w : Int) := by
  rw [value]
  exact Int.emod_nonneg _ (cast_pos w).ne'

theorem value_lt : digit w p + (half w : Int) < (radix w : Int) := by
  rw [value]
  exact Int.emod_lt_of_pos _ (cast_pos w)

theorem offset_cast : (offset w p : Int) = digit w p + (half w : Int) :=
  Int.toNat_of_nonneg (value_nonneg w p)

theorem offset_lt : offset w p < radix w := by
  have := value_lt w p
  rw [← offset_cast] at this
  exact_mod_cast this

theorem digit_bound : (digit w p).natAbs < radix w := by
  have h := value_lt w p
  have k := value_nonneg w p
  have := half_lt w
  omega

theorem truncate (x : Int) (s : Nat) :
    ((x - ((x >>> s) <<< s)).toNat : Int) = x - 2^s * (x / 2^s) := by
  rw [Int.shiftRight_eq_div_pow,Int.shiftLeft_eq,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm (x / 2^s),← Int.emod_def]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem digits_cast :
    (digits w n p : Int) = p + (bias w n : Int) -
      (radix w : Int)^n * ((p + (bias w n : Int))/(radix w : Int)^n) := by
  unfold digits
  rw [truncate, pow_mul,radix,Nat.cast_pow,Nat.cast_ofNat]

theorem digits_zero : digits w 0 p = 0 := by
  have := digits_cast w 0 p
  simp only [pow_zero,Int.ediv_one,one_mul,sub_self] at this
  exact_mod_cast this

theorem digits_succ : digits w (n+1) p =
    offset w p + radix w * digits w n (shift w p) := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_mul,digits_cast,digits_cast,offset_cast,bias_succ,
    Nat.cast_add,Nat.cast_mul,pow_succ',← Int.ediv_ediv_of_nonneg (cast_pos w).le,
    ← add_assoc,Int.add_mul_ediv_left _ _ (cast_pos w).ne']
  unfold digit shift
  ring

end SJSUReplay.Radix
