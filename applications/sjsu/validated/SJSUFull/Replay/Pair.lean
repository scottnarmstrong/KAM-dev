/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Absolute
import Mathlib.Tactic.Ring

/-! Pairing adjacent lanes gives a radix whose weighted sum fits in one digit. -/

public section
namespace SJSUReplay.Radix

variable (w n : Nat) (p : Int)

theorem stripe_low : stripe w (n+1) % radix w = radix w - 1 := by
  have hr := radix_pos w
  have hm : radix w-1 < radix w := by omega
  cases n with
  | zero => rw [stripe,Nat.mod_eq_of_lt hm]
  | succ k => rw [stripe_step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]

theorem even_low (x : Nat) :
    even w (n+1) x % radix w = x % radix w := by
  have h := Nat.mod_lt x (radix_pos w)
  unfold even
  erw [Nat.and_mod_two_pow]
  change x % radix w &&& stripe w (n+1) % radix w = _
  rw [stripe_low,base_mask w _ h]

theorem paired :
    even w n (absolute w n p) + radix w * odd w n (absolute w n p) = absolute w n p := by
  cases n with
  | zero => simp [absolute_zero,even,odd]
  | succ n =>
    let x := absolute w (n+1) p
    have le : even w (n+1) x ≤ x := Nat.and_le_left
    have h : (x-even w (n+1) x) % radix w = 0 := by
      have e := even_low w n x
      have m := Nat.mod_add_div x (radix w)
      have t := Nat.mod_add_div (even w (n+1) x) (radix w)
      rw [e] at t
      have eq : x - even w (n+1) x =
          radix w * (x / radix w - even w (n+1) x / radix w) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [eq,Nat.mul_mod_right]
    change even w (n+1) x + radix w * odd w (n+1) x = x
    rw [odd,Nat.shiftRight_eq_div_pow]
    have hm := Nat.mod_add_div (x-even w (n+1) x) (radix w)
    rw [h,Nat.zero_add] at hm
    erw [hm,Nat.add_sub_of_le le]

theorem pair_even :
    even w (n+2) (absolute w (n+2) p) = (digit w p).natAbs +
      radix w^2 * even w n (absolute w n (shift w (shift w p))) := by
  rw [absolute_succ,absolute_succ]
  exact even_digits w n _ _ _ (digit_bound _ _) (digit_bound _ _)

theorem pair_odd :
    odd w (n+2) (absolute w (n+2) p) = (digit w (shift w p)).natAbs +
      radix w^2 * odd w n (absolute w n (shift w (shift w p))) := by
  apply Nat.eq_of_mul_eq_mul_left (radix_pos w)
  apply Nat.add_left_cancel (n := even w (n+2) (absolute w (n+2) p))
  rw [paired,pair_even,absolute_succ,absolute_succ]
  let q := shift w (shift w p)
  calc
    _ = (digit w p).natAbs + radix w * ((digit w (shift w p)).natAbs +
          radix w * (even w n (absolute w n q) + radix w * odd w n (absolute w n q))) := by
      rw [paired]
    _ = _ := by unfold q; ring

end SJSUReplay.Radix
