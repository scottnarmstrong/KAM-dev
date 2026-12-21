/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Conclusion

/-!
Repeated bounds on consecutive blocks can be checked once.
The interval tests still apply separately at every step.
-/

public section
namespace SJSULong.Observed

@[expose] def expand (n : ℕ) (rows : List Row) : List Row :=
  rows.flatMap (fun x ↦ List.replicate n x)

theorem shift (rows : List Row) (s : ℕ) :
    rows.foldl add s = s + rows.foldl add 0 := by
  induction rows generalizing s with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (add 0 a)]
    simp [add,Nat.add_assoc]

theorem same (n : ℕ) (x : Row) : (List.replicate n x).foldl add 0 = n * add 0 x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,shift,ih,Nat.succ_mul,Nat.add_comm]

theorem repeatWeight (n : ℕ) (rows : List Row) :
    (expand n rows).foldl add 0 = n * rows.foldl add 0 := by
  induction rows with
  | nil => simp [expand]
  | cons a xs ih =>
    rw [expand,List.flatMap_cons,List.foldl_append,same,shift,List.foldl_cons,
      shift xs (add 0 a),Nat.mul_add]
    rw [expand] at ih
    rw [ih]

end SJSULong.Observed
