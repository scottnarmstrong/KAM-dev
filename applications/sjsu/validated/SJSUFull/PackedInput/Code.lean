/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Words
import Mathlib.Tactic.Linarith

/-! The integer value and range of the decoded polynomial. -/

public section
namespace SJSUWords
open SJSUReplay SJSUReplay.Radix
variable {w b n x : Nat}

theorem unpack_succ (h : b ≤ w) (n x : Nat) :
    unpack w b (n+1) x = (((x%radix w : Nat):Int)-2^b) :: unpack w b n (x/radix w) := by
  have ht := SJSUWords.offset_lt h
  simp only [unpack,SJSUWords.offset,word,split,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ht,Nat.add_mul_div_left _ _ (radix_pos w),
    Nat.div_eq_of_lt ht,Nat.zero_add,Nat.cast_pow,Nat.cast_ofNat]

theorem check_values (h : b ≤ w) (v : valid w b n x = true) :
    ∀ a ∈ unpack w b n x, a.natAbs ≤ 2^b := by
  induction n generalizing x with
  | zero => simp [unpack,split]
  | succ n ih =>
    rw [unpack_succ h]
    intro a ha
    obtain ⟨hl,hh⟩ := SJSUWords.peel h v
    rcases List.mem_cons.mp ha with he | he
    · rw [he,show (2:Int)^b = ((2^b:Nat):Int) by simp]
      rw [pow_succ] at hl
      omega
    exact ih hh a he

theorem checked (h : b ≤ w) (v : valid w b (n+1) x = true) :
    SJSUPacked.checked (unpack w b (n+1) x) n b = true := by
  rw [SJSUPacked.checked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  exact ⟨split_length _ _ _ _,fun i hi => decide_eq_true (check_values h v i hi)⟩

theorem encoded (h : b ≤ w) (v : valid w b n x = true) :
    encode w (unpack w b n x) = code w b n x := by
  induction n generalizing x with
  | zero =>
    simp [valid,limit,repeatWord] at v
    simp [← v,unpack,code,SJSUWords.offset,repeatWord,split,encode]
  | succ n ih =>
    rw [unpack_succ h,encode_cons,ih (SJSUWords.peel h v).2,code,code,
      SJSUWords.offset,SJSUWords.offset,word]
    have eq := congrArg (Nat.cast : Nat → Int) (Nat.mod_add_div x (radix w))
    push_cast at eq ⊢
    linarith only [eq]

end SJSUWords
