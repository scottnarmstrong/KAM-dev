/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Scale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The first and second derivatives use respectively the multipliers i and
i(i−1). Dividing by powers of the radix drops their zero low digits.
-/

public section
namespace SJSUWords
open SJSUReplay SJSUReplay.Radix SJSUPacked

theorem first_aux (w j : Nat) (c : List Int) :
    applyWeights w id j c = encode w (diffAux j c) := by
  induction c generalizing j with
  | nil => rfl
  | cons a c ih =>
    rw [applyWeights,ih,diffAux,encode_cons]
    simp only [Nat.cast_add,Nat.cast_one,id_eq]

theorem second_aux (w j : Nat) (c : List Int) :
    applyWeights w falling (j+1) c = encode w (diffAux j (diffAux (j+1) c)) := by
  induction c generalizing j with
  | nil => rfl
  | cons a c ih =>
    rw [applyWeights,ih,diffAux,diffAux,encode_cons]
    simp only [falling,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring

theorem first_weights (w : Nat) (c : List Int) :
    applyWeights w id 0 c = (radix w:Int)*encode w (derivative c) := by
  cases c with
  | nil => simp [applyWeights,derivative,diffAux,encode]
  | cons a c => simp [applyWeights,first_aux,derivative]

theorem second_weights (w : Nat) (c : List Int) :
    applyWeights w falling 0 c = (radix w:Int)^2*encode w (derivative (derivative c)) := by
  match c with
  | [] => simp [applyWeights,derivative,diffAux,encode]
  | [a] => simp [applyWeights,falling,derivative,diffAux,encode]
  | _::_::c =>
    rw [applyWeights,applyWeights,second_aux]
    simp only [derivative,List.tail_cons,diffAux,falling,Nat.reduceSub,
      Nat.mul_zero,Nat.cast_zero,zero_mul,zero_add]
    rw [pow_two,mul_assoc,Nat.cast_one]

variable {n : Nat}

theorem once_eq (w b x : Nat) (hn : n ≤ 256) :
    once w b n x = encode w (derivative (unpack w b n x)) := by
  rw [once,scale_full _ _ _ _ _ _ (by intro j hj; exact hj.trans_le hn),first_weights]
  exact Int.mul_ediv_cancel_left _ (cast_pos w).ne'

theorem twice_eq (w b x : Nat) (hn : n ≤ 256) :
    SJSUWords.twice w b n x = encode w (derivative (derivative (unpack w b n x))) := by
  have hf (j : Nat) (hj : j < n) : falling j < 2^16 := by
    have := Nat.mul_le_mul (show j ≤ 255 by omega) (show j-1 ≤ 255 by omega)
    unfold falling
    omega
  rw [SJSUWords.twice,scale_full _ _ _ _ _ _ hf,second_weights]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (cast_pos w).ne')

end SJSUWords
