/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Init

/-!
# Integer distance limits for the accepted intervals
-/
@[expose] public section
namespace K47.Log

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem every_at {f : Nat → Bool} {n : Nat} (h : every f n = true) (i : Nat)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,rest⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact last
    · exact ih rest lt

-- Millionths of a quarter AU. The first four edges are relative to A.
def low : Nat → Nat
  | 0 => 310000
  | 1 => 1000000
  | 2 => 2600000
  | 3 => 3550000
  | 4 => 840000
  | 5 => 2430000
  | 6 => 3380000
  | 7 => 1550000
  | 8 => 2500000
  | 9 => 790000
  | _ => 0
def high : Nat → Nat
  | 0 => 340000
  | 1 => 1260000
  | 2 => 3000000
  | 3 => 4150000
  | 4 => 1420000
  | 5 => 3150000
  | 6 => 4320000
  | 7 => 4030000
  | 8 => 5200000
  | 9 => 6960000
  | _ => 0
end K47.Log
end
