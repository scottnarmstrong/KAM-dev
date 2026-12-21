/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Accel

/-!
The four lists of masks are small fixed data. Their agreement with
the bit tests of the direct derivative is checked once in the kernel.
-/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix SJSUWords

@[expose] def sameMasks (sel : Nat → Nat) (w n : Nat) (f : Nat → Nat) (k : Nat) :=
  (List.range k).all fun j => sel j == selector w f j n 0

theorem positionMasks :
    sameMasks (mask 543 7 positionBits) 543 75 falling 13 = true := by decide +kernel

theorem frameMasks :
    sameMasks (mask 383 6 frameBits) 383 45 falling 11 = true := by decide +kernel

theorem distanceMasks :
    sameMasks (mask 543 8 distanceBits) 543 149 id 8 = true := by decide +kernel

theorem forceMasks :
    sameMasks (mask 543 7 forceBits) 543 73 id 8 = true := by decide +kernel

variable {sel f : Nat → Nat} {w n k : Nat}

theorem selectSum_eq (h : sameMasks sel w n f k = true) (x : Nat) :
    selectSum sel x k = tally w n f x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sameMasks,List.range_succ,List.all_append,List.all_cons,List.all_nil,
      Bool.and_true,Bool.and_eq_true,beq_iff_eq] at h
    rw [selectSum,tally,h.2,ih h.1]

theorem scaled_eq (h : sameMasks sel w n f k = true) (b x : Nat) :
    scaled w b n sel k x =
      SJSUWords.scale w n f (clip w b n x) (SJSUWords.offset w b n) k := by
  simp only [scaled,tally_eq,selectSum_eq h]

theorem force_eq (x : Nat) : slope 543 162 73 x = forceSlope x := by
  unfold SJSUWords.slope SJSUWords.once forceSlope
  rw [scaled_eq forceMasks]

theorem distance_eq (x : Nat) : slope 543 330 149 x = distanceSlope x := by
  unfold SJSUWords.slope SJSUWords.once distanceSlope
  rw [scaled_eq distanceMasks]

theorem position_eq (x : Nat) : SJSUWords.accel 543 165 75 x = positionAccel x := by
  rw [accelState,positionAccel,scaled_eq positionMasks,tally_eq]
  rfl

theorem frame_eq (x : Nat) : SJSUWords.accel 383 99 45 x = frameAccel x := by
  rw [accelFrame,frameAccel,scaled_eq frameMasks,tally_eq]
  rfl

end SJSUFast
