/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Code
import Mathlib.Tactic.Ring

/-!
Select all coefficient positions where a multiplier has a given bit.
A single bitwise AND suffices to extract those positions.
-/

public section
namespace SJSUWords
open SJSUReplay SJSUReplay.Radix

theorem select (w : Nat) (f : Nat → Nat) (k n i x : Nat) :
    x &&& selector w f k (n+1) i =
      bit f k i * (x % radix w) + radix w*((x/radix w) &&& selector w f k n (i+1)) := by
  let a := if bit f k i = 0 then 0 else radix w-1
  have ha : a < radix w := by
    have := radix_pos w
    unfold a
    split <;> omega
  rw [selector,Nat.shiftLeft_eq,Nat.mul_comm,show 2^(w+1) = radix w from rfl,split_low _ _ ha]
  congr 1
  unfold a
  by_cases hb : bit f k i = 0
  · simp [hb]
  have ho : bit f k i = 1 := by unfold bit at *; omega
  rw [ite_eq_right hb,base_mask w _ (Nat.mod_lt x (radix_pos w)),ho,one_mul]

theorem select_bit (w : Nat) (f : Nat → Nat) (k n i x y : Nat) :
    ((x &&& selector w f k n i : Nat):Int)-((y &&& selector w f k n i : Nat):Int) =
    applyWeights w (bit f k) i (split w n x y) := by
  induction n generalizing i x y with
  | zero => simp [selector,split,applyWeights]
  | succ n ih =>
    rw [select,select,split,applyWeights,← ih]
    simp only [Nat.cast_add,Nat.cast_mul]
    ring

theorem layer (w : Nat) (f : Nat → Nat) (k i : Nat) (c : List Int) :
    applyWeights w (fun j => f j % 2^(k+1)) i c =
      applyWeights w (fun j => f j % 2^k) i c +
        (2:Int)^k * applyWeights w (bit f k) i c := by
  induction c generalizing i with
  | nil => simp [applyWeights]
  | cons a c ih =>
    rw [applyWeights,ih,applyWeights,applyWeights,Nat.mod_pow_succ]
    simp only [bit,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

end SJSUWords
