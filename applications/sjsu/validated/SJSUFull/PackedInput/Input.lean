/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.End

/-!
Mask off unused bits before interpreting a word. This gives a bounded
polynomial for every natural number, including unused entries of a table.
-/

public section
namespace SJSUWords
open SJSUReplay SJSUReplay.Radix

variable {w b n : Nat}

theorem clipped (w b n x : Nat) : valid w b n (clip w b n x) = true := by
  simp only [valid,clip,Nat.and_assoc,Nat.and_self,beq_self_eq_true]

theorem coeffs_checked (h : b ≤ w) (n x : Nat) :
    SJSUPacked.checked (coeffs w b (n+1) x) n b = true :=
  SJSUWords.checked h (clipped _ _ _ _)

theorem coeffs_value (h : b ≤ w) (n x : Nat) :
    encode w (coeffs w b n x) = value w b n x :=
  encoded h (clipped _ _ _ _)

theorem coeffs_slope (w b x : Nat) (hn : n ≤ 256) :
    encode w (SJSUPacked.derivative (coeffs w b n x)) = slope w b n x :=
  (once_eq w b _ hn).symm

theorem coeffs_accel (w b x : Nat) (hn : n ≤ 256) :
    encode w (SJSUPacked.derivative (SJSUPacked.derivative (coeffs w b n x))) =
      accel w b n x := (twice_eq w b _ hn).symm

theorem first (h : b ≤ w) (n x : Nat) :
    (coeffs w b (n+1) x)[0]? = some (lead w b (n+1) x) := by
  rw [coeffs,unpack_succ h]
  rfl

theorem second (h : b ≤ w) (n x : Nat) :
    (coeffs w b (n+2) x)[1]? = some (next w b (n+2) x) := by
  rw [coeffs,unpack_succ h,unpack_succ h]
  rfl

end SJSUWords
