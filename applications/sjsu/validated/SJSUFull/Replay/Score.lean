/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The modulus is 16 times the squared radix minus one. The pair of digits
contributes four times its first magnitude plus its second magnitude.
A reduction modulo this number implements the weights without a loop over digits.
-/

public section
namespace SJSUReplay.Radix

@[expose] def polynomial (w n : Nat) (p : Int) :=
  (4 * even w n (absolute w n p) + odd w n (absolute w n p))*4^n

variable (w n : Nat) (p : Int)

theorem modulus_succ : modulus w + 1 = 16*radix w^2 := by
  apply Nat.sub_add_cancel
  have := radix_pos w
  exact Nat.succ_le_of_lt (by positivity)

theorem polynomial_one : polynomial w 1 p = 4*slow w 1 p := by
  have h : even w 1 (digit w p).natAbs = (digit w p).natAbs := by
    rw [even,stripe]
    exact base_mask _ _ (digit_bound w p)
  rw [polynomial,absolute_one,odd,h,Nat.sub_self,Nat.zero_shiftRight,
    slow,slow,Nat.add_zero,Nat.add_zero]
  ring

theorem polynomial_step :
    polynomial w (n+2) p =
      (4*(digit w p).natAbs + (digit w (shift w p)).natAbs)*4^(n+2) +
      (modulus w+1)*polynomial w n (shift w (shift w p)) := by
  rw [polynomial,pair_even,pair_odd,polynomial,modulus_succ,pow_add]
  ring

theorem multiple : ∃ k, polynomial w n p = 4*slow w n p + modulus w*k := by
  induction n using Nat.twoStepInduction generalizing p with
  | zero => exact ⟨0,by simp [polynomial,absolute_zero,even,odd,slow]⟩
  | one => exact ⟨0,by rw [polynomial_one,mul_zero,add_zero]⟩
  | more n h _ =>
    let q := shift w (shift w p)
    obtain ⟨k,hk⟩ := h q
    refine ⟨k+polynomial w n q,?_⟩
    rw [polynomial_step,slow,slow]
    unfold q at *
    rw [hk,pow_add,pow_add]
    ring

theorem slow_bound : slow w n p ≤ 2*radix w*4^n := by
  induction n generalizing p with
  | zero => rw [slow]; exact Nat.zero_le _
  | succ n ih =>
    rw [slow]
    calc
      _ ≤ radix w * 4^(n+1) + 2*radix w*4^n :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (digit_bound w p).le) (ih _)
      _ ≤ _ := by
        rw [pow_succ]
        linarith [Nat.zero_le (radix w*4^n)]

theorem fits (h : 2*n ≤ w) : 4*slow w n p < modulus w := by
  have e : 4^n ≤ radix w := by
    rw [show (4:Nat) = 2^2 by decide, ← pow_mul,radix]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have f : slow w n p ≤ 2*radix w*radix w :=
    le_trans (slow_bound w n p) (Nat.mul_le_mul_left _ e)
  have h₀ : 0 < radix w ^ 2 := pow_pos (radix_pos w) _
  rw [mul_assoc, ← pow_two] at f
  rw [modulus]
  omega

theorem score_eq (h : 2*n ≤ w) : score w n p = 4*slow w n p := by
  change polynomial w n p % modulus w = _
  obtain ⟨k,hk⟩ := multiple w n p
  rw [hk,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (fits w n p h)]

end SJSUReplay.Radix
