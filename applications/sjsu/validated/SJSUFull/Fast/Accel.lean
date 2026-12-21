/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Join
import Mathlib.Tactic.Ring

/-!
For a second derivative, push all signed operations past the mask sums.
The word representing the biases can be reused for all the polynomials.
-/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix SJSUWords

theorem tally_eq (w n : Nat) (f : Nat → Nat) (x y k : Nat) :
    SJSUWords.scale w n f x y k = (tally w n f x k : Int) - (tally w n f y k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [SJSUWords.scale,ih,tally,tally,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    push_cast
    ring

theorem accel_eq {n k : Nat} (w b x : Nat) (hlen : n ≤ 256)
    (h : ∀ j, j < n → falling j < 2^k) :
    SJSUWords.accel w b n x = accel w b n k x := by
  rw [SJSUWords.accel,twice_eq w b _ hlen,accel,← tally_eq,
    scale_full _ _ _ _ _ _ h,second_weights]
  exact (Int.mul_ediv_cancel_left _ (pow_ne_zero _ (cast_pos w).ne')).symm

theorem accelState (x : Nat) :
    SJSUWords.accel 543 165 75 x = accel 543 165 75 13 x := by
  apply accel_eq _ _ _ (by decide)
  intro j hj
  have := Nat.mul_le_mul (show j ≤ 74 by omega) (show j-1 ≤ 73 by omega)
  unfold falling
  omega

theorem accelFrame (x : Nat) :
    SJSUWords.accel 383 99 45 x = accel 383 99 45 11 x := by
  apply accel_eq _ _ _ (by decide)
  intro j hj
  have := Nat.mul_le_mul (show j ≤ 44 by omega) (show j-1 ≤ 43 by omega)
  unfold falling
  omega

end SJSUFast
