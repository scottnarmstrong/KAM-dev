/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Rows
public import SJSUFull.Replay.Length
public import SJSUFull.Replay.Absolute
import Mathlib.Tactic.Ring

/-!
The sum of the unsigned lanes is obtained by reducing the packed
absolute values modulo the radix minus one.
-/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix SJSUPacked

theorem absolute_sum {w : Nat} (xs : List Int) (h : size xs < half w) :
    ∃ k, absolute w xs.length (encode w xs) = size xs + (radix w - 1)*k := by
  induction xs with
  | nil => exact ⟨0, by simp only [List.length_nil,absolute_zero,size,Nat.mul_zero]⟩
  | cons a xs ih =>
    rw [size] at h
    obtain ⟨k,hk⟩ := ih (by omega)
    have ha : a.natAbs < half w := by omega
    have d : digit w (encode w (a::xs)) = a := by
      rw [digit,peel xs ha,encode_cons,add_sub_cancel_right]
    refine ⟨size xs + radix w*k,?_⟩
    rw [List.length_cons,absolute_succ,d,peel xs ha,hk,size]
    have hb : radix w = radix w - 1 + 1 := by have := radix_pos w; omega
    rw [Nat.mul_add (radix w)]
    conv_lhs => arg 2; lhs; lhs; rw [hb]
    ring

theorem rowScore (x : Point) (h : SJSUReplay.norm x < half 191) :
    absolute 191 12 (packRow x) % (radix 191-1) = SJSUReplay.norm x := by
  have he : size (slots.map x) = SJSUReplay.norm x := by
    simp only [slots,List.map_cons,List.map_nil,size,SJSUReplay.norm,sum12,sum2,sum3,
      Nat.add_assoc,Nat.add_zero]
  have h12 : (slots.map x).length = 12 := by rw [List.length_map]; rfl
  obtain ⟨k,hk⟩ := absolute_sum (w := 191) (slots.map x) (by rwa [he])
  rw [h12,he] at hk
  rw [packRow,hk,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  exact h.trans_le (by decide)

end SJSUFast
