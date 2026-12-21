/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.MaskProof
public import SJSUFull.Fast.Widen
import Mathlib.Tactic.Ring

/-!
When a coefficient list is needed at two bases, the second encoding can
be obtained directly from the first without forming the list of integers.
-/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix SJSUWords

theorem rebase_eq {w b : Nat} (h : b ≤ w) (z n x : Nat) :
    encode z (unpack w b n x) = (rebase w z n x:Int) - (SJSUWords.offset z b n:Int) := by
  induction n generalizing x with
  | zero => simp [unpack,split,encode,rebase,SJSUWords.offset,repeatWord]
  | succ n ih =>
    rw [unpack_succ h,encode_cons,ih,rebase,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
      show 2^(w+1) = radix w from rfl,show 2^(z+1) = radix z from rfl]
    rw [SJSUWords.offset,SJSUWords.offset,word]
    push_cast
    ring

theorem atBase_eq {w b : Nat} (h : b ≤ w) (z n x : Nat) :
    encode z (coeffs w b n x) = atBase w z b n x :=
  rebase_eq h z n (clip w b n x)

theorem repack_zero (a b k : Nat) : repack a b k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repack,Nat.zero_mod,Nat.zero_div,ih,Nat.mul_zero,Nat.zero_add]

theorem same {w b n m x : Nat} (z : Nat) (h : b ≤ w) (hn : n ≤ m)
    (hv : valid w b n x = true) :
    repack (w+1) (z+1) m x = rebase w z n x := by
  induction n generalizing m x with
  | zero =>
    simp [valid,limit,repeatWord] at hv
    rw [← hv,repack_zero,rebase]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [repack,rebase,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_comm,
        show 2^(w+1) = radix w from rfl,ih (by omega) (SJSUWords.peel h hv).2]

theorem wider_eq {w b z n k : Nat} (h : b ≤ w) (hz : w ≤ z) (hn : n ≤ 2^k) (x : Nat) :
    encode z (coeffs w b n x) = wider w z b n k x := by
  rw [atBase_eq h,wider,widen_eq (Nat.succ_le_succ hz) (by omega),
    same z h hn (clipped _ _ _ _)]
  rfl

theorem radial_eq (d : Pair) (r : Interaction) (star : Bool) :
    SJSUWords.radial d r star = radial d r star := by
  have eq : encode 895 r.read.s = wider 543 895 330 149 8 r.s :=
    wider_eq (by decide) (by decide) (by decide) r.s
  unfold SJSUWords.radial radial usingWord
  generalize 1280-126 = k
  rw [eq,force_eq,distance_eq]

theorem localTest_eq (d : Pair) (r : Interaction) (star : Bool) :
    interaction d r star = localTest d r star := by
  have hj (x : Nat) : encode 543 (coeffs 383 99 43 x) = wider 383 543 99 43 6 x :=
    wider_eq (by decide) (by decide) (by decide) x
  simp only [interaction,localTest,radial_eq,Interaction.read,Edge.j,Interaction.j,hj]

theorem edges_eq (d : Input) (x : Fields) : interactions d x = edges d x := by
  simp only [interactions,edges,localTest_eq]

end SJSUFast
