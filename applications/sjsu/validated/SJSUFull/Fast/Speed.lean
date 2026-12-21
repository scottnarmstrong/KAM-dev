/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Step
public import SJSUFull.Fast.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For B the radix, put m = 4 B - 1. The first two centered base-m
digits of the scaled evaluation are the value and first derivative
numerators at 1/4. The quotient uses the same shift as atEnd.
-/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix SJSUPacked SJSUWords

theorem empty : horner [] = 0 := by
  have ha := horner_abs []
  simp only [size, List.length_nil, pow_zero, mul_zero] at ha
  omega

theorem expandEnd (c : List Int) :
    horner c = 4*c.foldl (fun p a => 4*p+a) 0 := by
  induction c with
  | nil => simp [empty]
  | cons a c ih =>
    rw [horner_cons,List.foldl_cons,affine,ih,pow_succ]
    ring

theorem succ (c : List Int) (j : Int) :
    horner (diffAux (j+1) c) = horner (diffAux j c) + horner c := by
  induction c generalizing j with
  | nil => simp [diffAux,empty]
  | cons a c ih =>
    rw [diffAux,diffAux,horner_cons,horner_cons,horner_cons,ih]
    simp only [diff_len]
    ring

theorem velocity_cons (a : Int) (c : List Int) :
    horner (derivative (a::c)) = horner (derivative c) + horner c := by
  have H := succ c 0
  rw [zero_add] at H
  rw [derivative,List.tail_cons,H]
  cases c with
  | nil => rfl
  | cons b c =>
    simp only [derivative,List.tail_cons,diffAux,zero_mul,horner_cons,
      zero_add]

theorem both (w : Nat) (c : List Int) :
    ∃ k : Int, encode w c * 4^c.length =
      horner c + (4*(radix w:Int)-1) *
        (horner (derivative c) + (4*(radix w:Int)-1)*k) := by
  induction c with
  | nil => exact ⟨0,by simp [encode,derivative,empty,diffAux]⟩
  | cons a c ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨horner (derivative c) + 4*(radix w:Int)*k,?_⟩
    rw [encode_cons,List.length_cons,horner_cons,velocity_cons,pow_succ]
    rw [add_mul,mul_assoc _ (encode w c),← mul_assoc (encode w c),hk]
    ring

theorem speed_eq (w : Nat) (c : List Int) (z : Int)
    (h : 4^c.length * size c ≤ radix w)
    (hd : 4^(derivative c).length * size (derivative c) ≤ radix w)
    (len : (derivative c).length = c.length-1) :
    speedEnd w c.length (encode w c) z = close (derivative c) z := by
  have ha := (horner_abs c).trans h
  have hb := (horner_abs (derivative c)).trans hd
  have hr := radix_pos w
  have eq : slopeNumerator w c.length (encode w c) = horner (derivative c) := by
    obtain ⟨k,hk⟩ := both w c
    simp only [slopeNumerator,hk]
    rw [add_right_comm,Int.add_mul_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add,add_right_comm,
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.add_sub_cancel _ _
  rw [speedEnd,eq,close,len,expandEnd]

end SJSUFast
