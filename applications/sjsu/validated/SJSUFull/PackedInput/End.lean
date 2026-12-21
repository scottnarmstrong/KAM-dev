/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Diff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
For B the radix, reduction modulo 4B−1 substitutes 1/4 for B.
The digit bounds make the signed value after multiplication by 4ⁿ unique.
-/

public section
namespace SJSUWords
open SJSUReplay SJSUReplay.Radix SJSUPacked

def horner (c : List Int) : Int := 4*c.foldl (fun p a => 4*p+a) 0

theorem affine (c : List Int) (p : Int) :
    c.foldl (fun x a => 4*x+a) p =
      c.foldl (fun x a => 4*x+a) 0 + 4^c.length*p := by
  induction c generalizing p with
  | nil => simp
  | cons a c ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,ih (4*0+a),List.length_cons,pow_succ]
    ring

theorem horner_cons (a : Int) (c : List Int) :
    horner (a::c) = a*4^(c.length+1) + horner c := by
  rw [horner,List.foldl_cons,affine,horner,pow_succ]
  ring

theorem numerator (w : Nat) (c : List Int) :
    ∃ k : Int, encode w c * 4^c.length = horner c + (4*(radix w:Int)-1)*k := by
  induction c with
  | nil => exact ⟨0,by simp [encode,horner]⟩
  | cons a c ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + encode w c * 4^c.length,?_⟩
    rw [encode_cons,List.length_cons,horner_cons,pow_succ]
    linarith only [hk]

theorem horner_abs (c : List Int) :
    (horner c).natAbs ≤ 4^c.length * size c := by
  induction c with
  | nil => decide
  | cons a c ih =>
    rw [horner_cons,List.length_cons,size,Nat.mul_add,Nat.mul_comm _ a.natAbs]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Int.natAbs_mul,Int.natAbs_pow]
      exact Nat.le_refl _
    exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ _)))

theorem endpoint_eq (w : Nat) (c : List Int) (z : Int)
    (h : 4^c.length * size c ≤ radix w) :
    endpoint w c.length (encode w c) z = close c z := by
  have hh := (horner_abs c).trans h
  have hr := radix_pos w
  have hv : atEnd w c.length (encode w c) = horner c := by
    obtain ⟨k,hk⟩ := numerator w c
    simp only [atEnd,hk]
    rw [add_right_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.add_sub_cancel _ _
  rw [endpoint,hv]
  rfl

end SJSUWords
