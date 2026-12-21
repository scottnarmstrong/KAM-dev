/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Mask

/-! Reconstruct index-weighted sums from logarithmically many masks. -/

public section
namespace SJSUWords
open SJSUReplay SJSUReplay.Radix

theorem zero_weights (w i : Nat) (c : List Int) : applyWeights w (fun _ => 0) i c = 0 := by
  induction c generalizing i <;> simp [applyWeights, *]

theorem scale_eq (w n : Nat) (f : Nat → Nat) (x y k : Nat) :
    scale w n f x y k = applyWeights w (fun j => f j % 2^k) 0 (split w n x y) := by
  induction k with
  | zero => simp only [scale,pow_zero,Nat.mod_one,zero_weights]
  | succ k ih =>
    rw [scale]
    rw [ih,select_bit,layer]

theorem exact_weights (w k : Nat) (f : Nat → Nat) (i : Nat) (c : List Int)
    (h : ∀ j, i ≤ j → j < i+c.length → f j < 2^k) :
    applyWeights w (fun j => f j % 2^k) i c = applyWeights w f i c := by
  induction c generalizing i with
  | nil => rfl
  | cons a c ih =>
    simp only [List.length_cons] at h
    rw [applyWeights,applyWeights,Nat.mod_eq_of_lt (h i le_rfl (by omega))]
    rw [ih (i+1) (fun j hj hl => h j (by omega) (by omega))]

theorem scale_full (w b n : Nat) (f : Nat → Nat) (x k : Nat)
    (h : ∀ j, j < n → f j < 2^k) :
    scale w n f x (SJSUWords.offset w b n) k =
      applyWeights w f 0 (unpack w b n x) := by
  rw [scale_eq,unpack]
  apply exact_weights
  intro j _ hj
  rw [split_length,Nat.zero_add] at hj
  exact h j hj

end SJSUWords
