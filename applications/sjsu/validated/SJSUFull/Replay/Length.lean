/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Read
public import SJSUFull.Replay.Score
import Mathlib.Tactic.Ring

/-!
The degree and the sum of absolute coefficients are tracked before any
packed value is interpreted. An identity on the coefficients can therefore
be checked with shorter digits, while keeping the original test as the target.
-/

public section
namespace SJSUReplay
open SJSUPacked

theorem encode_eq (xs : List Int) : encode 895 xs = SJSUPacked.pack xs := by
  change xs.foldr (fun (a z : Int) => a + (z <<< 896)) 0 = _
  simp only [Int.shiftLeft_eq',SJSUPacked.pack,SJSUPacked.base]

theorem encode_cons (w : Nat) (a : Int) (xs : List Int) :
    encode w (a::xs) = a + (Radix.radix w : Int)*encode w xs := by
  rw [Int.mul_comm]
  unfold encode
  rw [List.foldr_cons, Int.shiftLeft_eq']
  rfl

theorem encode_plus (w : Nat) (xs ys : List Int) :
    encode w (plus xs ys) = encode w xs + encode w ys := by
  induction xs generalizing ys with
  | nil => simp [plus,encode]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus,encode]
    | cons y ys =>
      rw [plus,encode_cons,encode_cons,encode_cons,ih]
      ring

theorem encode_scale (w : Nat) (a : Int) (xs : List Int) :
    encode w (scale a xs) = a * encode w xs := by
  induction xs with
  | nil => simp [scale,encode]
  | cons x xs ih =>
    rw [show scale a (x::xs) = a*x :: scale a xs from rfl,encode_cons,encode_cons,ih]
    ring

theorem encode_conv (w : Nat) (xs ys : List Int) :
    encode w (conv xs ys) = encode w xs * encode w ys := by
  induction xs with
  | nil => simp [conv,encode]
  | cons x xs ih =>
    rw [conv,encode_plus,encode_scale,encode_cons,encode_cons,ih]
    ring

theorem peel {w : Nat} {a : Int} (xs : List Int) (ha : a.natAbs < Radix.half w) :
    Radix.shift w (encode w (a::xs)) = encode w xs := by
  have hr := Radix.cast_pos w
  rw [Radix.shift,encode_cons,add_right_comm,Int.add_mul_ediv_left _ _ hr.ne']
  have he : (Radix.radix w : Int) = 2*(Radix.half w : Int) := by
    exact_mod_cast Radix.twice w
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

theorem same_total {w u : Nat} (xs : List Int) (hw : size xs < Radix.half w)
    (hu : size xs < Radix.half u) :
    Radix.slow w xs.length (encode w xs) = Radix.slow u xs.length (encode u xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [size] at hw hu
    have d (k : Nat) (h : a.natAbs < Radix.half k) :
        Radix.digit k (encode k (a::xs)) = a := by
      rw [Radix.digit,peel xs h,encode_cons,add_sub_cancel_right]
    rw [List.length_cons,Radix.slow,Radix.slow,d w (by omega),d u (by omega),
      peel xs (by omega),peel xs (by omega),ih (by omega) (by omega)]

theorem upper_eq (p : Int) :
    Radix.shift 895 p = SJSUPacked.upperDigits p := by
  have he : Radix.half 895 = SJSUPacked.base/2 := by decide +kernel
  have hb : Radix.radix 895 = SJSUPacked.base := by decide +kernel
  simp only [Radix.shift, he, hb, SJSUPacked.upperDigits]

theorem total_eq (n : Nat) (p : Int) :
    Radix.slow 895 n p = SJSUPacked.total n p := by
  have hb : Radix.radix 895 = SJSUPacked.base := by decide +kernel
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Radix.slow,Radix.digit,SJSUPacked.total,ih,upper_eq,hb]

theorem weighted_eq (w : Nat) (a : Int) (n e num den : Nat) :
    weighted w a n e num den =
      decide (Radix.slow w (n+1) a * den ≤ 4^(n+1)*2^e*num) := by
  unfold weighted
  split
  · next h =>
    simp only [Radix.score_eq _ _ _ h,Nat.mul_assoc,
      Nat.mul_le_mul_left_iff (by decide : 0 < 4)]
  · rfl

end SJSUReplay
