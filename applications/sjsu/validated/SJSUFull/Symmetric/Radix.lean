/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Symmetric.Tests
import SJSUFull.Replay.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
When a packed integer is small enough, all its higher balanced digits vanish.
The reduced range still computes the entire weighted sum of absolute coefficients.
-/

public section
namespace SJSUReplay.Symmetric
open Radix

theorem shift_bound {w b : Nat} {p : Int} (h : p.natAbs ≤ b * radix w) :
    (shift w p).natAbs ≤ b := by
  have hh : |p| ≤ (b : Int) * radix w := by
    rw [← Int.natCast_natAbs, ← Nat.cast_mul]
    exact_mod_cast h
  have h₀ := abs_le.mp hh
  have h₁ : (half w : Int) < radix w := by exact_mod_cast half_lt w
  have h₂ : -(b : Int) ≤ shift w p := by
    rw [shift,Int.le_ediv_iff_mul_le (cast_pos w), neg_mul]
    omega
  have h₃ : shift w p < (b : Int)+1 := by
    rw [shift,Int.ediv_lt_iff_lt_mul (cast_pos w),add_mul,one_mul]
    omega
  omega

theorem shift_zero {w : Nat} {p : Int} (h : p.natAbs ≤ half w - 1) :
    shift w p = 0 := by
  have h₀ := half_pos w
  have h₁ := Radix.twice w
  apply Int.ediv_eq_zero_of_lt <;> omega

theorem slow_zero (w n : Nat) : slow w n 0 = 0 := by
  have h : shift w 0 = 0 := shift_zero (by simp)
  induction n with
  | zero => rfl
  | succ n ih => simp only [slow,digit,h,mul_zero,sub_zero,Int.natAbs_zero,zero_mul,ih,add_zero]

theorem slow_pad (w k t : Nat) (p : Int)
    (h : p.natAbs ≤ (half w - 1) * radix w ^ k) :
    slow w (t+(k+1)) p = 4^t * slow w (k+1) p := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero,mul_one] at h
    rw [Nat.zero_add,slow,shift_zero h,slow_zero,slow,slow,pow_add]
    ring
  | succ k ih =>
    rw [pow_succ,← mul_assoc] at h
    rw [Nat.add_succ,slow,slow,ih _ (shift_bound h),pow_add]
    ring

theorem narrow_eq {w k n : Nat} (h : k ≤ n) (p : Int) (e num den : Nat) :
    narrow w k p n e num den = weighted w p n e num den := by
  unfold narrow
  split
  next hp =>
    have hs := slow_pad w k (n-k) p hp
    have hl : n-k+(k+1) = n+1 := by omega
    rw [hl] at hs
    have h₁ : 4^(n+1) = 4^(n-k)*4^(k+1) := by rw [← pow_add,hl]
    simp only [weighted_eq,hs,h₁,Nat.mul_assoc,
      Nat.mul_le_mul_left_iff (by positivity : 0 < (4 : Nat)^(n-k))]
  rfl

end SJSUReplay.Symmetric
