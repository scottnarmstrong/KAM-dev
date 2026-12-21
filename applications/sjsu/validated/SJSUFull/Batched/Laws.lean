/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Batched.Arithmetic
import Mathlib.Tactic.Ring

/-!
Grouping the evaluation in fours gives the original signed encoding for arbitrary
lists, including short tails. The same identities apply to second derivatives.
-/

public section
namespace SJSUReplay.Batched

theorem join_eq (s : Nat) (a z : Int) : join s a z = a + (z <<< s) := by
  by_cases hz : z = 0
  · simp [join,hz]
  simp only [join,beq_iff_eq,hz,↓reduceIte,Int.natCast_shiftLeft,Int.natCast_natAbs]
  split
  next h => rw [abs_of_neg h,Int.neg_shiftLeft,sub_neg_eq_add]
  next h => rw [abs_of_nonneg (le_of_not_gt h)]

theorem pair_eq (s : Nat) (a b z : Int) :
    join (2*s) (join s a b) z = a + ((b + (z <<< s)) <<< s) := by
  simp only [join_eq,two_mul,Int.shiftLeft_add,Int.add_shiftLeft,add_assoc]

theorem four_eq (s : Nat) (a b c d z : Int) :
    four s a b c d z = a + ((b + ((c + ((d + (z <<< s)) <<< s)) <<< s)) <<< s) := by
  rw [four,show 4*s = 2*(2*s) by omega,pair_eq]
  simp only [join_eq,two_mul,Int.shiftLeft_add,Int.add_shiftLeft,add_assoc]

theorem pack_eq (w : Nat) (xs : List Int) : pack w xs = encode w xs := by
  induction xs using pack.induct <;>
    simp_all only [pack,encode,List.foldr_nil,List.foldr_cons,four_eq,↓pair_eq,join_eq]

theorem acc_eq (w : Nat) (k : Int) (xs : List Int) :
    acc w k xs = Symmetric.acceleration w k xs := by
  induction k, xs using acc.induct <;>
    simp_all only [acc,Symmetric.acceleration,four_eq,↓pair_eq,join_eq,factor,mul_assoc,
      add_assoc,show (1 : Int)+1 = 2 from rfl,show (2 : Int)+1 = 3 from rfl,
      show (3 : Int)+1 = 4 from rfl]

end SJSUReplay.Batched
